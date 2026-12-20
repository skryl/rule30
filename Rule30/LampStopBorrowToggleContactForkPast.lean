import Rule30.LampStopBorrowToggleContactRun

/-!
During approach the westward-moving sign shares the same
effective pressure for every command. The final seventeen ticks
exclude the fixed register marker for every possible continuation.
-/
namespace Rule30.LampStop.Borrow.Toggle.Contact.Fork
open HiddenTile (Strip)
open HiddenTile.Restart (ladder under realized Past)
set_option Elab.async false
set_option maxHeartbeats 25000000
set_option maxRecDepth 12000

def pair : Nat → Nat
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | _ => 0

def Driven (x : Row) (T : Nat) :=
  ∀r,0<r → r≤T → Strip (run x (T-r)) (7-↑r) 2 (pair r)

def prior : Nat → Nat → Bool
  | 0 => fun i=>patch.testBit (126-i)
  | r+1 => fun i=>(ladder (pair (r+1)) (prior r) (i+1)).1

variable {u x y : Row} {q r T : Nat} {p : Int}

private theorem previous (d : Strip u p 2 q)
    (h : ∀i : Nat,i<43 → run u 1 (p-↑i)=prior r i)
    (n : Nat) (l : n≤43) :
    (u (p-↑n),u (p-↑n+1))=ladder q (prior r) n := by
  induction n with
  | zero =>
    have a := d 0 (by decide)
    have b := d 1 (by decide)
    simp only [Int.natCast_zero,Int.natCast_one,Int.add_zero] at a b
    rw [Int.natCast_zero,Int.sub_zero,a,b,ladder]
  | succ n ih =>
    have g := ih (by omega)
    rw [ladder,←g,←h n (by omega),show p-↑(n+1:Nat)=p-↑n-1 by omega]
    simp [run,Rule30.step,localRule,HiddenTile.Station.prepend]

theorem earlier (d : Driven x T) (h : ∀i,i<7 → run x T i=launch y i)
    (r : Nat) (l : r≤T) (i : Nat) (a : i<43) :
    run x (T-r) (7-↑r-↑i-1)=prior r i := by
  induction r generalizing i with
  | zero =>
    rw [Nat.sub_zero,Int.natCast_zero,Int.sub_zero,h _ (by omega),prior,
      show (7:Int)-↑i-1= -120+↑(126-i:Nat) by omega]
    exact packed y _ (by omega)
  | succ r ih =>
    have q := previous (r:=r) (d (r+1) (by omega) l) (by
      intro j b
      rw [←run_add,show T-(r+1)+1=T-r by omega,
        show (7:Int)-↑(r+1:Nat)-↑j=7-↑r-↑j-1 by omega,ih (by omega) _ b])
      (i+1) (by omega)
    simp only [prior,←q,show (7:Int)-↑(r+1:Nat)-↑(i+1:Nat)=7-↑(r+1:Nat)-↑i-1 by omega]

private theorem absence : ∀r : Fin 18, 0<r.val →
    ¬∀j : Fin 8, r.val+j.val≤22 →
      prior r.val (22-r.val-j.val)=Probe.marker.testBit (20+j.val) := by decide +kernel

theorem short (d : Driven x T) (h : ∀i,i<7 → run x T i=launch y i)
    (l : 0<r) (b : r<18) (a : r≤T) :
    ¬Probe.detector.fires (run x (T-r)) := by
  intro m
  apply absence ⟨r,b⟩ l
  intro j g
  simp only at g ⊢
  rw [←earlier d h _ a _ (by omega),
    show (7:Int)-↑r-↑(22-r-j.val:Nat)-1= -36+↑(20+j.val:Nat) by omega]
  exact (Probe.fires _).mp m ⟨_,by omega⟩

end Rule30.LampStop.Borrow.Toggle.Contact.Fork
