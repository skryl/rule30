import Rule30.DoubleTapePentRadixTripleStreamStop

/-! One fixed quiet installation. Flipping one of three generated
writes on an arbitrary productive visit selects any positive alarm
turn. No future literal or operating phase is changed. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst.Zero
open Pair (bits)
open Seven (splice)
open Seven.Six (Reports)

def data : Schedule := ⟨9,fun _ => (false,false)⟩
def a (x : Row) (m : Nat) := splice x (putA (orbit x (3*m)) true) (3*m) 64348
def b (x : Row) (m : Nat) := splice x (putB (orbit x (3*m)) true) (3*m) 66389
def c (x : Row) (m : Nat) := splice x (putC (orbit x (3*m)) false) (3*m) 68430
def select (x : Row) (n : Nat) :=
  if n%3=0 then c x (n/3) else if n%3=1 then a x (n/3) else b x (n/3)

theorem periodic : data.Repeats 1 := ⟨by decide,fun _ => rfl⟩
theorem pass (m : Nat) : data.test m=true := by
  change eval 9 false false=true
  decide

theorem live (m : Nat) : data.live m=true := by
  induction m with
  | zero => rw [Schedule.live]
  | succ m ih => rw [Schedule.live,pass,ih];rfl

variable {x : Row}

theorem visit (s : Installed x data) (m : Nat) :
    Visit (orbit x (3*m)) 0 9 (false,false) (Station.deck data.operations (3*m+1)) := by
  have t := s.start m
  rw [live] at t
  exact t

theorem original (s : Installed x data) (m : Nat) :
    let z := orbit x (3*m)
    run z 64348 2402=false ∧ run z 66389 1460=false ∧ run z 68430 518=true ∧
    Carry (run z period) data m false false true := by
  have t := (visit s m).pins
  have q := s.carry m
  dsimp only at q ⊢
  rw [t.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2] at q ⊢
  exact ⟨rfl,rfl,pass 0,q⟩

theorem left (s : Installed x data) (m : Nat) : Reports (a x m) (3*m+2) := by
  have h := (visit s m).singleA rfl true
  exact s.stop (m:=m) (a:=true) (b:=false) (l:=5189) (s.quiet pass) h (by decide) (by decide)

theorem right (s : Installed x data) (m : Nat) : Reports (b x m) (3*m+3) := by
  have h := (visit s m).singleB rfl true
  exact s.stop (m:=m) (a:=false) (b:=true) (l:=3148) (s.quiet pass) h (by decide) (by decide)

theorem last (s : Installed x data) (m : Nat) : Reports (c x m) (3*m+1) := by
  have h := (visit s m).last false
  exact s.stop (m:=m) (a:=false) (b:=false) (l:=1107) (s.quiet pass) h (by decide) (by decide)

theorem all (s : Installed x data) (n : Nat) : Reports (select x n) (n+1) := by
  rw [select]
  split
  · rw [show n+1=3*(n/3)+1 by omega]
    exact last s _
  split
  · rw [show n+1=3*(n/3)+2 by omega]
    exact left s _
  rw [show n+1=3*(n/3)+3 by omega]
  exact right s _

theorem experiment :
    ∃e : Encoding,let x := e.row [true]
      Installed x data ∧ Tag.Quiet x ∧ (∀n,Reports (select x n) (n+1)) ∧
      (simulation periodic).Rel (CTS.initial _ [true]) x := by
  obtain ⟨e,s⟩ := installation periodic
  exact ⟨e,s,s.quiet pass,all s,⟨_,0,s,rfl,rfl⟩⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst.Zero
