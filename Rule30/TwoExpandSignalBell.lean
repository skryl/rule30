import Rule30.TwoExpandSignalRecord

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Stop

def bell : Detector :=
  ⟨-200,List.ofFn (fun i : Fin 202 =>
    if i.val=201 then true else root.testBit (200-i.val)),by
      intro h
      have a := congrArg List.length h
      rw [List.length_ofFn] at a
      contradiction⟩

set_option maxRecDepth 6000 in
theorem bell_iff :
    bell.fires x ↔ (∀ i : Nat, i≤200 → x (-↑i)=root.testBit i) ∧ x 1=true := by
  constructor
  · intro h
    refine ⟨?_,h ⟨201,by simp [bell]⟩⟩
    intro i le
    have k := h ⟨200-i,by simp [bell];omega⟩
    simp only [bell,List.get_eq_getElem,List.getElem_ofFn,if_neg (by omega : 200-i≠201),
      show 200-(200-i)=i by omega,show (-200:Int)+↑(200-i:Nat)= -↑i by omega] at k
    exact k
  rintro ⟨h,e⟩ ⟨i,hi⟩
  simp only [bell,List.length_ofFn] at hi
  simp only [bell,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i u
    rw [u];exact e
  rw [show (-200:Int)+↑i= -↑(200-i:Nat) by omega]
  exact h (200-i) (by omega)

theorem permanent (q : Live x 0 b destination) (t : Nat) :
    bell.fires (run x t) ↔ t%17=0 ∧ b=true := by
  have u := (q.data.landed q.left).run t
  rw [bell_iff]
  constructor
  · rintro ⟨e,a⟩
    apply (FastReturn.restored u).mp
    rw [FastReturn.alarm_iff]
    refine ⟨?_,a⟩
    intro i
    exact (e i.val (by omega)).trans (initial ⟨i.val,by omega⟩)
  rintro ⟨e,rfl⟩
  refine ⟨?_,(FastReturn.alarm_iff.mp ((FastReturn.restored u).mpr ⟨e,rfl⟩)).2⟩
  intro i l
  rw [u.1,initial ⟨i,by omega⟩]
  simp [destination,Latched.col,Latched.read,e]

def same (z t : Nat) := tests ((z ^^^ root) ^^^ marker) t

def clear (z t span : Nat) : Nat → Bool
  | 0 => true
  | i+1 =>
    (decide (t+34=span ∨ t+17=span) || !same z t) && clear (cycle z) (t+1) span i

theorem excluded {i t span : Nat} (h : clear (evolves z t) t span k=true)
    (v : t≤i) (l : i<t+k) (p : same (evolves z i) i=true) : i+34=span ∨ i+17=span := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    simp only [clear,Bool.and_eq_true] at h
    by_cases e : t=i
    · subst t;simpa [p] using h.1
    exact ih (t:=t+1) h.2 (by omega) (by omega)

theorem restrict {i span s : Nat} (p : ∀ j : Nat,j<384 → x (-↑j)=z.testBit j)
    (h : clear z 0 s span=true) (l : i<span) (w : span≤179)
    (g : bell.fires (run x i)) : i+34=s ∨ i+17=s := by
  apply excluded (z:=z) (t:=0) (k:=span) h (by omega) (by omega)
  rw [same,tests_ok]
  intro j a d
  have e := (tracked p i j a (by omega)).symm.trans ((bell_iff.mp g).1 j d)
  simp [Nat.testBit_xor,e]

end Stop

end Rule30.Two.Expand.Signal
