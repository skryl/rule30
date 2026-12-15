import Rule30.CompassBellApertureSevenShore
import Rule30.Plan.Pinned

/-!
The alternating tail in Shore forces the alarm to become silent.
This applies to every binary input, regardless of validity. It
bounds the raw scanner language on its prepared domain.
-/
namespace Rule30.Watched.Control.Seven.Edge.Shore
open Plan.Pinned (Held)
open Tag (Bits)

def horizon (w : Bits) := 9*((offset w+offset w%2)/2+2)

theorem closed (w : Bits) : Held (run (code.row w) (horizon w)) 2 := by
  let n := offset w+offset w%2
  have p : n%2=0 := by unfold n;omega
  have h : Plan.Pinned.Alternating (code.row w) (-↑n-2) := by
    have a (i : Int) (g : i< -↑n) : code.row w i=stripe i := by
      rw [Encoding.row,if_pos (show i<code.start w from g),west,stripe]
      change decide ((-↑n-i-1).toNat%2=1)=_
      rw [decide_eq_decide];omega
    refine ⟨?_,fun i l => ?_⟩
    · rw [a _ (by omega),stripe,decide_eq_true (by omega)]
    rw [a _ (by omega),a _ (by omega),alternative]
  have v := Plan.Pinned.spread (Plan.Pinned.pin_of_alternating h) (n/2+2)
  rw [show -↑n-2+2*↑(n/2+2:Nat)=(2:Int) by omega] at v
  exact v

theorem silence (w : Bits) (t : Nat) (l : horizon w≤t) :
    run (code.row w) t 2=true := by
  have v := closed w (t-horizon w)
  rw [←run_add,Nat.add_sub_of_le l] at v
  exact v

theorem bounded (w : Bits) : detects w ↔
    ∃ t<horizon w,detector.fires (run (code.row w) t) := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,by
      by_cases e : horizon w≤t
      · exact False.elim (Bool.false_ne_true (((signal _).mp h).2.1.symm.trans (silence w t e)))
      omega,h⟩
  rintro ⟨t,_,p⟩
  exact ⟨t,p⟩

theorem Ready.bounded {w : Bits} (u : Ready w) : reaches w ↔
    ∃ t<horizon w,detector.fires (run (code.row w) t) :=
  u.exact.trans (Shore.bounded w)

theorem short (s : Row) (l : ∃ h : Nat, Held (run s h) 2) :
    detector.eventually s ↔ ∃ t,run s t 2=false ∧ run s t 3=true := by
  constructor
  · rintro ⟨t,p⟩
    exact ⟨t,((signal _).mp p).2⟩
  rintro ⟨t,a,b⟩
  obtain ⟨h,u⟩ := l
  apply Classical.byContradiction
  intro z
  have f (i : Nat) : run s (t+i) 2=false ∧ run s (t+i) 3=true := by
    induction i with
    | zero => exact ⟨a,b⟩
    | succ i ih =>
      have g : run s (t+i) 1=true := by
        cases e : run s (t+i) 1
        · exact False.elim (z ⟨_,(signal _).mpr ⟨e,ih⟩⟩)
        rfl
      rw [←Nat.add_assoc,run,step,step,show (2:Int)-1=1 by decide,show (2:Int)+1=3 by decide,
        show (3:Int)-1=2 by decide,g,ih.1,ih.2]
      simp [localRule]
  have e := u t
  rw [←run_add,Nat.add_comm] at e
  exact Bool.false_ne_true ((f h).1.symm.trans e)

end Rule30.Watched.Control.Seven.Edge.Shore
