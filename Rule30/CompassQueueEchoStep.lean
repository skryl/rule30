import Rule30.CompassQueueEchoTail

/-!
One application of the interpreter. The program slot advances
cyclically in the finite control. The number of copies is read from
the moving header, including when that slot has an empty appendant.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Echo
open CTS (Program)
open Pulse (Word)

def Route (L : Trace) (s m t : Nat) :=
  if m=0 then t=s else ∃ l r, Tail L s l r ∧ Copies l r m s t

def entry (size d i : Nat) (x : Row) (b : Bool) :=
  if b then Queue.read size d x (3*i) else 0

def Command (size d : Nat) (L : Trace) (s i : Nat) (b : Bool) (t : Nat) :=
  ∃ z, Read L s (some b) z ∧ Route L (z.win b) (entry size d i (L s) b) t

variable {L : Trace} {s t j : Nat} {p : Program} {w : Word} {u : Bool}

theorem Launch.route (h : Launch p L s j w) (v : Word) :
    Route L s (signals v) t ↔ t=s+2^(limit j w)*body v := by
  have a : 2^(limit j w+1)*signals v=2^(limit j w)*body v := by
    rw [Nat.pow_succ,Nat.mul_assoc,show 2*signals v=body v from twice v]
  rw [Route,←a]
  split
  · rename_i e
    simp [e]
  constructor
  · rintro ⟨l,r,z,g⟩
    rw [h.separation z,Copies.exact] at g
    exact g
  intro v
  obtain ⟨l,z⟩ := h.endpoints
  exact ⟨l,_,z,(Copies.exact ..).mpr v⟩

theorem Launch.slot (h : Launch p L s j (u::w)) :
    entry p.size (data p).length (phase p j).val (L s) u=signals (production p j u) := by
  have e : phase p (3*(phase p j).val)=phase p j := by
    apply Fin.ext
    change (3*(phase p j).val)/3%p.size=(phase p j).val
    rw [Nat.mul_div_cancel_left _ (by decide),Nat.mod_eq_of_lt (phase p j).isLt]
  rw [entry,h.here,Queue.read,install,panel,Panel.deck,retained,retrieved,e]
  cases u <;> simp [signals,production,body]

theorem Launch.bounded (h : Launch p L s j (u::w)) :
    entry p.size (data p).length (phase p j).val (L s) u < 2^((data p).length/p.size) := by
  rw [h.slot,length,Nat.mul_div_cancel _ p.positive]
  cases u
  · simp [signals,production,body];exact Nat.two_pow_pos _
  change signals (p.rules (phase p j))<2^width p
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (enough ..))

theorem Launch.command (h : Launch p L s j (u::w)) (b : Bool) :
    Command p.size (data p).length L s (phase p j).val b t ↔
      b=u ∧ t=s+cost p j u w := by
  unfold Command
  constructor
  · rintro ⟨z,a,g⟩
    obtain ⟨v,rfl⟩ := h.exact.mp a
    obtain rfl := Option.some.inj v
    rw [h.slot,h.survivor.route,chosen,Nat.add_assoc] at g
    exact ⟨rfl,g⟩
  rintro ⟨rfl,e⟩
  refine ⟨_,h.read,?_⟩
  rw [h.slot,h.survivor.route,chosen,Nat.add_assoc]
  exact e

theorem Launch.advance (h : Launch p L s j (u::w)) :
    Launch p L (s+cost p j u w) (j+3) (w++production p j u) :=
  h.move (crossed ..).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Echo
