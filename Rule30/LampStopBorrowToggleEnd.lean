import Rule30.LampStopBorrowToggleWatchRun
import Rule30.LampStopBorrowToggleVerify

/-! Return a finite program to the common alternating background.
Check all possible eastern inputs until the background covers enough
of the observer to exclude a match forever. -/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600
namespace Closed
open HiddenTile.Restart (Past Bar)

def rest (i : Int) := decide (i%2=0)
def next (v : List Nat) := Verify.distinct (v.flatMap fun p =>
  [HiddenTile.Restart.push (p%2^24)%2^24,
   HiddenTile.Restart.push (2^24+p%2^24)%2^24])

def quiet (v : List Nat) : Nat → Bool
  | 0 => v.all (fun p => p%256==170)
  | k+1 => v.all (fun p => (p >>> 4)%128 != 86) && quiet (next v) k

set_option maxHeartbeats 10000000 in
theorem final : ∀op s,quiet [(pulse op s 3).bits] 23=true := by decide +kernel

variable {x : Row} {t u p : Nat} {v : List Nat}

theorem permanent (h : Past x (-23)) (t : Nat) : Past (run x t) (-23) := by
  intro i l
  have a : Bar x 0 (i-↑t) (-24) := fun j _ r => h j (by omega)
  simpa using a.move (by decide) t i (by omega) (by omega)

theorem more (h : Past x (-23)) (e : Strip (run x t) (-23) 24 p) (m : p∈v) :
    ∃r∈next v, Strip (run x (t+1)) (-23) 24 r := by
  have z : run x t (-24)=true := permanent h t _ (by decide)
  rcases e.branch with a|a
  · exact ⟨_,Verify.mem (List.mem_flatMap.mpr ⟨p,m,by simp⟩),
      (HiddenTile.Restart.pushStep (b:=-24) a z).trim (by decide) rfl⟩
  exact ⟨_,Verify.mem (List.mem_flatMap.mpr ⟨p,m,by simp⟩),
    (HiddenTile.Restart.pushStep (b:=-24) a z).trim (by decide) rfl⟩

theorem falseMatch (e : Strip x (-23) 24 p) (h : Watch.detector.fires x) :
    (p >>> 4)%128=86 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (128:Nat)=2^7 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases l : i<7
  · have a := h ⟨i,l⟩
    have d : ∀i : Fin Watch.detector.pattern.length,
        Watch.detector.pattern.get i=(86:Nat).testBit i.val := by decide +kernel
    rw [decide_eq_true l,Bool.true_and,←e (4+i) (by omega),
      show -23+↑(4+i:Nat)=Watch.detector.start+↑i by change -23+↑(4+i:Nat)=(-19:Int)+↑i;omega]
    exact a.trans (d ⟨i,l⟩)
  rw [decide_eq_false l,Bool.false_and,Nat.testBit_lt_two_pow (by
    exact Nat.lt_of_lt_of_le (show 86<2^7 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem covered (h : Past x (-23)) (e : Strip (run x t) (-23) 24 p)
    (r : p%256=170) (u : Nat) : ¬Watch.detector.fires (run x (t+u)) := by
  have a : Bar x t (-17-↑u) (-16) := by
    intro i _ l
    by_cases z : i< -23
    · exact permanent h t i z
    have m := e.trim (m:=8) (q:=170) (by decide) r
    have q : ∀k : Fin 8, (170:Nat).testBit k.val=decide ((-23+↑k.val:Int)%2=0) :=
      by decide +kernel
    have g := (m (i+23).toNat (by omega)).trans (q ⟨(i+23).toNat,by omega⟩)
    simpa only [show -23+↑(i+23).toNat=i by omega] using g
  intro hit
  have b : run x (t+u) (-17)=true := hit ⟨2,by decide⟩
  have c : run x (t+u) (-17)=false := a.move (by decide) u (-17) (by omega) (by decide)
  exact Bool.false_ne_true (c.symm.trans b)

theorem safe (h : Past x (-23)) (e : Strip (run x t) (-23) 24 p)
    (m : p∈v) (q : quiet v u=true) (r : Nat) :
    ¬Watch.detector.fires (run x (t+r)) := by
  induction u generalizing t p v r with
  | zero =>
    rw [quiet,List.all_eq_true] at q
    exact covered h e (beq_iff_eq.mp (q p m)) r
  | succ u ih =>
    rw [quiet,Bool.and_eq_true,List.all_eq_true] at q
    cases r with
    | zero =>
      intro hit
      have a := q.1 p m
      simp [falseMatch e hit] at a
    | succ r =>
      obtain ⟨b,k,z⟩ := more h e m
      rw [show t+(r+1)=t+1+r by omega]
      exact ih z k q.2 r

theorem silent (h : Past x (-23)) {op s : Bool}
    (e : Strip x (-23) 24 (pulse op s 3).bits) (t : Nat) :
    ¬Watch.detector.fires (run x t) := by
  simpa using safe (t:=0) h e (List.mem_singleton_self _) (final op s) t

end Closed
end Rule30.LampStop.Borrow.Toggle
