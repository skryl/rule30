import Rule30.PentaTollSwiftWakeRulerWindow

/-!
An exact continuous-path alarm for an arbitrary number of literal
gate inputs. Each high target generates one pulse. Each low target
generates none. A single change of an A literal changes a single
report at most, at an exactly specified date and precisely when the
second operand enables the gate.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
set_option Elab.async false
set_option maxHeartbeats 1800000

def pulse (w : List Inputs) := watch (seed (data w))
def whenAt (i : Nat) := 2^(depth i)+2

variable {w : List Inputs} {i t k : Nat} {p : Inputs}

theorem stopWindow (w : List Inputs) (h : 0<k) :
    pulse w (2^k+2) ↔ window (data w) k := by
  have a := (stops h).2
  have b := (stops h).1.symm.trans a
  have same (u : Nat) (r : Int) (l : 0≤r) :
      run (seed (data w)) (2^k+u) (↑(2^k+u:Nat)-↑k+r)=
        slot (seed (data w)) u (↑k-r) := by
    have e := repeated (clear w) k 1 u (↑k-r) (by omega)
    rw [Nat.mul_one,slot,Ruler.frame,show -(↑k-r)+↑(2^k+u:Nat)=↑(2^k+u:Nat)-↑k+r by omega] at e
    exact e
  have c := same 2 0 (by decide)
  rw [Int.add_zero,Int.sub_zero] at c
  have q (r : Int) (l : 0≤r) :
      run (seed (data w)) (2^k+1) (↑(2^k+2:Nat)-↑k+r)=
        slot (seed (data w)) 1 (↑k-(r+1)) := by
    rw [show ↑(2^k+2:Nat)-↑k+r= ↑(2^k+1:Nat)-↑k+(r+1) by omega,
      same 1 (r+1) (by omega)]
  rw [pulse,watch,show (2^k+2:Nat)-1=2^k+1 by rfl,a,b,location,date,
    Nat.mul_zero,Nat.zero_add,Nat.mul_one,c,same 2 6 (by decide),
    q 6 (by decide),q 8 (by decide)]
  exact ⟨And.right,fun e => ⟨Nat.succ_pos _,e⟩⟩

theorem agrees (w : List Inputs) (h : 0<k) :
    pulse w (2^k+2) ↔ signal w (date k 0) := by
  rw [stopWindow w h,equivalent,signal,restored (clear w)]
  rfl

theorem measured (w : List Inputs) (i : Nat) :
    pulse w (whenAt i) ↔ high w i := by
  rw [whenAt,agrees w (by unfold depth;omega),each]

theorem allTimes (w : List Inputs) (t : Nat) :
    pulse w t ↔ ∃ i,t=whenAt i ∧ high w i := by
  constructor
  · intro e
    obtain ⟨k,v,rfl⟩ := onlyStops e
    obtain ⟨i,rfl,g⟩ := (exactSlot w k 0).mp ((agrees w v).mp e)
    exact ⟨i,rfl,g⟩
  rintro ⟨i,rfl,e⟩
  exact (measured w i).mpr e

theorem increasing {i j : Nat} (h : i<j) : whenAt i<whenAt j := by
  unfold whenAt
  exact Nat.add_lt_add_right (Nat.pow_lt_pow_of_lt (by decide)
    (by unfold depth;omega)) _

theorem firstPulse (a : high w i) (h : ∀ j,j<i → ¬high w j) :
    pulse w (whenAt i) ∧ ∀ t,t<whenAt i → ¬pulse w t := by
  refine ⟨(measured w i).mpr a,?_⟩
  intro t l b
  obtain ⟨j,rfl,v⟩ := (allTimes w t).mp b
  rcases Nat.lt_trichotomy j i with e|rfl|e
  · exact h j e v
  · omega
  have := increasing e
  omega

theorem pulseEffect (h : w[i]?=some p) (t : Nat) :
    (¬(pulse w t ↔ pulse (w.set i p.toggle) t)) ↔ p.b=true ∧ t=whenAt i := by
  constructor
  · intro a
    have e : ∃ k,0<k ∧ t=2^k+2 := by
      by_cases n : pulse w t
      · exact onlyStops n
      by_cases b : pulse (w.set i p.toggle) t
      · exact onlyStops b
      exact False.elim (a ⟨fun c => False.elim (n c),fun c => False.elim (b c)⟩)
    obtain ⟨k,v,rfl⟩ := e
    rw [agrees w v,agrees _ v,effectAt h] at a
    exact ⟨a.1,by rw [a.2];rfl⟩
  rintro ⟨b,rfl⟩
  have a : 0<depth i := by unfold depth;omega
  rw [whenAt,agrees w a,agrees _ a,effectAt h]
  exact ⟨b,rfl⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
