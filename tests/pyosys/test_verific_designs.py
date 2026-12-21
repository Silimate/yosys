# SILIMATE: designs used one after another in one thread share the Verific session;
# the second used to wait forever for the first to finish an import it never started
import multiprocessing
import sys
import tempfile
from pathlib import Path

add_sub = Path(__file__).absolute().parent.parent / "arch" / "common" / "add_sub.v"

def run():
	from pyosys import libyosys as ys
	first = ys.Design() # kept alive, so the second cannot reuse its address
	with tempfile.NamedTemporaryFile("r") as help_log:
		first.run_pass(["tee", "-q", "-o", help_log.name, "help", "verific"])
		if "No such command" in help_log.read():
			return # built without Verific
	first.run_pass("verific -reset_autoidx")
	second = ys.Design()
	second.run_pass(["verific", "-sv", str(add_sub)])
	second.run_pass("verific -import top")
	second.run_pass("select -assert-mod-count 1 top")

# In a child, so a deadlock fails the test instead of hanging it
child = multiprocessing.get_context("fork").Process(target=run)
child.start()
child.join(300)
if child.is_alive():
	child.kill()
	sys.exit("the second design never got the Verific session")
sys.exit(child.exitcode)
