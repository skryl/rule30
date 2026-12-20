import Rule30.LampStopOctaveLookupProgram

/-!
Factor the fixed tape at any selected entry. The trail depends on the
route taken. The installed program and the residual stations do not.
-/
namespace Rule30.LampStop.Octave.Lookup
open HiddenFollow.Phase
open Wander (Cmd space time value)

def hop (s : Stage) (u : List Stage) (d : Bool) :=
  weights (pitch u) s.data++book s u (s.address d)++gate (s.fetch d)

def trail : List Stage → List Stage → Bool → List Cmd
  | [],_,_ => []
  | s::v,u,d => hop s (v++u) d++trail v u (s.fetch d)

private theorem split_line (f : Nat → List Cmd) (n k : Nat) (l : k<n) :
    ∃w,line f n = line f k++(f k++w) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [line]
    by_cases h : k=n
    · exact ⟨[],by rw [h,List.append_nil]⟩
    obtain ⟨w,e⟩ := ih (by omega)
    exact ⟨w++f n,by rw [e];simp only [List.append_assoc]⟩

theorem hop_split (s : Stage) (u : List Stage) (d : Bool) :
    ∃w,program (s::u)=hop s u d++(program u++w) := by
  obtain ⟨w,e⟩ := split_line (fun i => entry u (program u) (s.table i)) (2*s.data.length+1)
    (s.address d) (Nat.lt_succ_of_le (bound d s.data))
  exact ⟨repair u (s.fetch d)++w,by
    rw [program,e]
    simp only [entry,hop,book,Stage.fetch,List.append_assoc]⟩

theorem split_program (v u : List Stage) (d : Bool) :
    ∃w,program (v++u)=trail v u d++(program u++w) := by
  induction v generalizing d with
  | nil => exact ⟨[],by simp [trail]⟩
  | cons s v ih =>
    obtain ⟨w,e⟩ := hop_split s (v++u) d
    obtain ⟨r,l⟩ := ih (s.fetch d)
    exact ⟨r++w,by rw [List.cons_append,e,l,trail];simp only [List.append_assoc]⟩

theorem hop_flight (s : Stage) (u : List Stage) (d : Bool) :
    Flight d (hop s u d) (↑(pitch u)*(3094*(92*↑s.data.length))+3094) (s.fetch d) := by
  obtain ⟨e,l⟩ := pages (balanced u) s d (s.address d)
  apply (((weights_flight d _ _).next l).next (gate_flight e _)).move
  rw [←Int.mul_add,←Int.mul_add 3094,Stage.address,Int.sub_add_cancel]

theorem travel (v u : List Stage) (d : Bool) :
    Flight d (trail v u d) (stations (v++u)-stations u) (compute v d) := by
  induction v generalizing d with
  | nil => simpa [trail,compute] using Flight.empty d
  | cons s v ih =>
    apply ((hop_flight s (v++u) d).next (ih (s.fetch d))).move
    rw [List.cons_append,stations]
    omega

theorem before (v u : List Stage) : stations u ≤ stations (v++u) := by
  induction v with
  | nil => exact Int.le_refl _
  | cons s v ih =>
    rw [List.cons_append,stations]
    have a : 0≤(↑(pitch (v++u)):Int)*(3094*(92*↑s.data.length)) :=
      Int.mul_nonneg (by omega) (by omega)
    omega

theorem combine (v u : List Stage) (d : Bool) :
    compute (v++u) d=compute u (compute v d) := by
  induction v generalizing d with
  | nil => rfl
  | cons s v ih => exact ih (s.fetch d)

end Rule30.LampStop.Octave.Lookup
