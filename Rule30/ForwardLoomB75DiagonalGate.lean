import Rule30.ForwardLoomB75DiagonalChart

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! All three active contacts lie on one 33-tick segment of the same
speed-one diagonal. Bypasses do not inspect the contact value. -/

def issue (y : Row) := route plate 1081 y
def port (x : Row) := plan.port (start x) 1081 plate.width
def bit (x : Row) (u : Nat) := run x (12972+u) (200+↑u)
def offset (i : Nibble) := if i=5 then 2 else if i=6 then 24 else 35
def read (x : Row) (i : Nibble) := bit x (offset i)
def result (i : Nibble) (b : Bool) : Nibble :=
  if i=5 then branch5 b else if i=6 then branch6 b else if i=9 then branch9 b
  else if i=4 then 5 else 11
def accepts (i : Nibble) := i=5 ∨ i=6 ∨ i=9 ∨ i=4 ∨ i=8

variable {x y : Row} {i j : Nibble}

theorem same {p : Int} (l : p<0) (h : ∀k : Int,p+13570≤k → k<0 → x k=y k) :
    issue x p=issue y p := by
  apply route_same plate 1081 l
  intro k a q
  exact h _ (by change p+3043+9*↑(1081:Nat)+↑(798:Nat)≤k at a;omega) q

theorem exposed (g : Ready x (issue y) i) :
    plate.Set (port x) (delay i) ∧ LeftEq (port x) (plate.bottom y) := by
  have a := (routed (r:=plate) (n:=1081) (y:=y) g (by decide)).sent
  have q := (launch (y:=plate.arm plan west 1081 y) g).1
  refine ⟨Receiver.prepared a q (by decide) aligned,?_⟩
  intro k l
  have e := Receiver.install a q (by decide) k (by have := aligned.1;omega)
  rw [Receiver.panel,if_pos l] at e
  exact e

theorem observe (x : Row) (u : Nat) : input plate (port x) u=bit x u := by
  rw [input,port,Transit.Plan.port,Holly.Home.Nine.frameView,
    ←Ruler.add,frame,start,Fir.view_run,view,←run_add,bit]
  change run x (662+(12310+u)) (-645+(-11465-798+798+↑(12310+u:Nat)))=_
  congr 1 <;> omega

theorem restored (x : Row) : frame (port x) plate.ticks=run x 13570 := by
  funext k
  rw [port,Transit.Plan.port,Holly.Home.Nine.frameView,←Ruler.add,frame,
    start,Fir.view_run,view,←run_add]
  change run x (662+(12310+598)) (-645+(-11465-798+k+↑(12310+598:Nat)))=_
  congr 1 <;> omega

theorem active {u v : Nat} (f : Bool → Nibble) (g : Ready x (issue y) i)
    (c : (front plate u).Works (delay i) plate.width v) (l : u≤plate.ticks)
    (h : ∀b,tail plate u v b (span (f b)) (code (f b))) :
    Ready (run x 13570) y (f (bit x u)) := by
  obtain ⟨t,e⟩ := exposed g
  have m := listen t calm (by have := TagRelay.Apex.range i;omega) aligned.1 c l (h _) e
  rw [restored,observe] at m
  exact ⟨m.1,m.2⟩

theorem quiet (g : Ready x (issue y) i)
    (c : plate.Works (delay i) (span j) (code j)) : Ready (run x 13570) y j := by
  obtain ⟨t,e⟩ := exposed g
  have m := t.receive calm (by have := TagRelay.Apex.range i;omega) aligned.1 c e
  rw [restored] at m
  exact ⟨m.1,m.2⟩

set_option maxRecDepth 12000

theorem returned (g : Ready x (issue y) i) (a : accepts i) :
    Ready (run x 13570) y (result i (read x i)) := by
  rcases a with rfl|rfl|rfl|rfl|rfl
  · have eq : ∀b,result 5 b=branch5 b := by decide +kernel
    rw [eq,read,show offset 5=2 by decide]
    exact active (u:=2) (v:=cut5) branch5 g guard5 (by decide) read5
  · have eq : ∀b,result 6 b=branch6 b := by decide +kernel
    rw [eq,read,show offset 6=24 by decide]
    exact active (u:=24) (v:=cut6) branch6 g guard6 (by decide) read6
  · have eq : ∀b,result 9 b=branch9 b := by decide +kernel
    rw [eq,read,show offset 9=35 by decide]
    exact active (u:=35) (v:=cut9) branch9 g guard9 (by decide) read9
  · exact quiet (j:=5) g bypass4
  exact quiet (j:=11) g bypass8

end Rule30.ForwardLoom.B75.Diagonal
