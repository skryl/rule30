import Rule30.ForwardLoomFunnelTiming

/-! One uninterrupted raw clock. Every move uses the physical
header. The packet appears at the indicated data tap on the same
tick as its complete parse. -/
namespace Rule30.ForwardLoom.Funnel
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)

variable (xs : Word) (v : Bool)

def view (i : Nat) := frame (board xs v) (atTick xs v i)

theorem visible (i : Nat) : view xs v i=(reader xs v).row (stamp xs v i) := rfl

theorem header (i : Nat) : (reader xs v).table 5 (view xs v i)=[true,true,true,true,true] :=
  (reader xs v).rawRead (loaded xs v) (stamp xs v i)

theorem decode {i : Nat} (g : Flare.Focus.Path.live program (words xs v) i) (k : Nat) (z : Word) :
    (reader xs v).parse (view xs v i) k z=true ↔ k=3*i ∧ z=(stage xs v i).tape :=
  (reader xs v).parsed (n:=stamp xs v i) (Flare.Focus.Path.reaches g).2 k z

theorem step {i : Nat} (g : ¬CTS.halted (stage xs v i))
    (h : Flare.Focus.Path.live program (words xs v) i) :
    let c := reader xs v
    let n := stamp xs v i
    let s := stage xs v i
    c.State s n ∧ c.parse (view xs v i) (3*i) s.tape=true ∧
    ∃ t,0<t ∧ (∀ d,c.RawMove (Fast.shape program) (view xs v i) d ↔ d=t) ∧
      n+t=stamp xs v (i+1) ∧ c.State (CTS.next s) (n+t) :=
  Flare.Focus.Path.move (loaded xs v) rfl (i:=i)
    (fun j l => if a : j<i then h j a else by rw [show j=i by omega];exact g)

theorem output (k : Nat) (z : Word) :
    (reader xs true).parse (frame (board xs true) (contact xs)) k z=true ↔
      k=3*(size xs.length+1) ∧ z=packet := by
  rw [←time,←view,decode _ _ (active xs),generated]
  rfl

theorem earlier (i : Nat) (l : i≤size xs.length) {k : Nat} {z : Word}
    (h : (reader xs v).parse (view xs v i) k z=true) : clean z := by
  have q := (decode xs v (i:=i) (fun j h => available xs v j (by omega)) _ _).mp h
  rw [q.2]
  exact fresh xs v i l

theorem returning (k : Nat) :
    let i := size xs.length+1+4*k
    let c := reader xs true
    (stage xs true i).tape.length=k+2 ∧
    c.parse (view xs true i) (3*i) (List.replicate (k+2) true)=true ∧
    ∃ t,0<t ∧ (∀ d,c.RawMove (Fast.shape program) (view xs true i) d ↔ d=t) ∧
      stamp xs true i+t=stamp xs true (i+1) ∧
      c.State (CTS.next (stage xs true i)) (stamp xs true i+t) := by
  dsimp only
  have q := step xs true (inexhaustible xs (size xs.length+1+4*k)) (fun j _ => inexhaustible xs j)
  have e := q.2.1
  rw [grows] at e
  exact ⟨by rw [grows];simp [train],e,q.2.2⟩

theorem echo :
    ∃n,(reader xs false).parse ((reader xs false).row n) (3*(size xs.length+1)) packet=true := by
  have g := small xs false
  let n := limitAge xs.length-launch 0 (words xs false)
  have a : (reader xs false).E+n=launch (3*(size xs.length+1)) packet :=
    Nat.add_sub_of_le (Nat.le_of_lt g)
  exact ⟨n,((reader xs false).parsed a _ _).mpr ⟨rfl,rfl⟩⟩

end Rule30.ForwardLoom.Funnel
