import Rule30.TrackQuorumPursuitAdaptive

/-! A single source-independent calendar avoids 11 on a long
common window. It chooses between sites zero and one by the
universal reference row, never inspecting the installed input. -/
namespace Rule30.TrackQuorum.Pursuit
open Header (reference)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def side (x : Row) (t : Nat) : Int := if run x t 0 then 1 else 0

def shield (m t : Nat) : Int := if run reference (t%m+1) 1 then 1 else 0

def Suppressed (x : Row) (m : Nat) := ∀t : Nat,t+1<m →
  ¬(run x t (shield m t)=true ∧ run x (t+1) (shield m (t+1))=true)

variable {x : Row} {m t : Nat}

theorem both (h : run x t (side x t)=true) : run x t 0=true ∧ run x t 1=true := by
  cases z : run x t 0 <;> simp [side,z] at h ⊢
  exact h

theorem skip (t : Nat) (x : Row) :
    ¬(run x t (side x t)=true ∧ run x (t+1) (side x (t+1))=true) := by
  rintro ⟨f,g⟩
  have h := (both g).2
  rw [run,step,localRule,Int.sub_self,(both f).1,(both f).2] at h
  contradiction

theorem calendar (l : 0<m) :
    Periodic (shield m) 0 m ∧ Pair (shield m) 0 0 ∧ Near (shield m) := by
  refine ⟨⟨l,fun t _ => by simp [shield,Nat.add_mod_right]⟩,
    fun t _ => by unfold shield;split <;> simp,
    fun t _ _ => by unfold shield;split <;> omega⟩

theorem suppress (a : ∀t : Nat,t<m → run x t 0=run reference (t+1) 1) : Suppressed x m := by
  have h (u : Nat) (l : u<m) : shield m u=side x u := by
    rw [shield,side,Nat.mod_eq_of_lt l,a _ l]
  intro t k
  rw [h _ (by omega),h _ k]
  exact skip t x

/-- With the first 2200 dates alone, 11 is the sole length-two
word that a periodic bounded path can avoid in this central band. -/
theorem classify (b : Band x) (u v : Bool) :
    (∀s : Nat → Int,Near s → (∃n,Periodic s 0 n) → Early x s u v) ↔ (u,v)≠(true,true) := by
  constructor
  · intro h w
    cases w
    have z := calendar (m:=2200) (by decide)
    obtain ⟨t,_,k,g⟩ := h _ z.2.2 ⟨_,z.1⟩
    exact suppress (x:=x) (m:=2200) (fun t l => b t l 0 (by decide) (by decide)) t k g
  intro h s q _
  obtain ⟨f,g,k⟩ := unavoidable b q
  cases u <;> cases v
  · exact f
  · exact k
  · exact g
  exact False.elim (h rfl)

theorem dormant (P w : Word) (l : m+2≤Header.width P) :
    Suppressed ((Queue.code (Track.Shape.table P)).row w) m :=
  suppress (fun t h => Header.common P w t 0 (by omega) (by omega))

def horizon : Nat := 50000000000000

theorem room : horizon+2≤Header.width Track.Twin.Fixed.P := by
  have a := (Header.lower Track.Twin.Fixed.P).2
  have b := Track.Alphabet.capacity_min (Track.Twin.symbols Universal.size)
    (Track.Twin.controller Universal.program)
  rw [Track.Twin.Fixed.P,Track.Twin.payload,Track.Alphabet.program_length,
    Track.Alphabet.size,Track.Twin.Fixed.base] at a
  rw [Track.Twin.Fixed.base] at b
  rw [Track.Twin.Fixed.P,Track.Twin.payload,horizon]
  omega

theorem protectedWindow {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    Suppressed (Track.Fixed.encoding.row (Track.Fixed.input p s)) horizon ∧
    Suppressed (Track.Twin.Fixed.row p s) horizon :=
  ⟨dormant Track.Fixed.P _ (Nat.le_trans (by decide) Header.fixedSize),
   dormant Track.Twin.Fixed.P _ room⟩

end Rule30.TrackQuorum.Pursuit
