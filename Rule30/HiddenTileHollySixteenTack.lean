import Rule30.HiddenTileHollyEdge

/-! A common launcher with sixteen possible states. Commands and
the western continuation are independent of the state. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen
open Ivy.Bud (Stored check)
open Recurrent (frame)

abbrev Nibble := Fin 16
def span (i : Nibble) : Nat := [27,30,32,32,30,29,28,30,31,33,36,36,37,37,38,37][i.val]!
def code (i : Nibble) : Nat := [45863155,164292800,308976198,4111078851,641195824,67291056,149898072,37227766,263375955,1096015232,56982193382,30287286211,977050672,36649942960,67039196632,38368109686][i.val]!
def Ready (x y : Row) (i : Nibble) := Stored x y (span i) (code i)

def send := [210616]
def length (i : Nibble) : Nat := [28,30,31,32,29,28,30,31,33,36,38,37,36,38,37,37][i.val]!
def stem (i : Nibble) : Nat := [195175052,739965660,1722809432,369096876,64584448,47361632,152033216,1986282240,1894975628,41524324812,25455220440,7951166636,57468502400,256771411040,60401318336,18267743616][i.val]!
private def outPlan (i : Nibble) : Two.Feedback.Control.Dense.Steps := [
  [(28,"33331")],
  [(30,"33133")],
  [(31,"33331")],
  [(32,"33313")],
  [(29,"33331")],
  [(28,"33331")],
  [(30,"33331")],
  [(31,"13333")],
  [(33,"33133")],
  [(36,"33331")],
  [(38,"33331")],
  [(37,"33331")],
  [(36,"33313")],
  [(38,"33133")],
  [(37,"33331")],
  [(37,"33331")]][i.val]!

set_option maxRecDepth 6500
set_option maxHeartbeats 70000000

theorem outgoing : send.all guard=true := by decide +kernel

private theorem outTest (i : Nibble) :
    check (length i) (stem i) send (outPlan i) (span i) (code i)=true := by
  decide +revert +kernel

theorem sent {x y : Row} {i : Nibble} (g : Ready x (batch send y) i) :
    Stored (frame x 1) y (length i) (stem i) :=
  Holly.route outgoing g (outTest i)

end Rule30.HiddenTile.Holly.Home.Sixteen
