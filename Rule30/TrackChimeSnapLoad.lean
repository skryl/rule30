import Rule30.TrackChimeSnapLayer

/-! The initializer now skips one pulse, then uses digits 3 and 5.
No initial date or delay is supplied. -/
namespace Rule30.TrackChime.Snap
open HiddenTile.Ivy.Fifo (Word line)
open Divider (Wire Train Part)
set_option Elab.async false
set_option maxHeartbeats 400000

def skip (f : Wire) (t : Nat) := f t && decide (0<Divider.tally f t)

theorem once {f : Wire} {q : Nat} (h : Train f 0 q) : Train (skip f) q q := by
  refine ⟨h.1,fun t => ?_⟩
  rw [skip,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨p,e⟩
    obtain ⟨k,rfl⟩ := (h.2 t).mp p
    rw [h.count] at e
    exact ⟨k-1,by rw [Nat.add_comm q,←Nat.succ_mul,show (k-1).succ=k by omega,Nat.zero_add]⟩
  rintro ⟨k,rfl⟩
  rw [Nat.add_comm q,←Nat.succ_mul,←Nat.zero_add ((k+1)*q)]
  exact ⟨(h.2 _).mpr ⟨_,rfl⟩,by rw [h.count];omega⟩

def stages : Word → Wire → Wire
  | [],f => f
  | b::v,f => stages v (Divider.choose f 8 (letter b))

theorem chain (a : Word) {f : Wire} {n q : Nat} (h : Train f n q) :
    Train (stages a f) (n+pack a*q) (8^a.length*q) := by
  induction a generalizing f n q with
  | nil => simpa [stages,pack] using h
  | cons b a ih =>
    have k : letter b<8 := by cases b <;> decide
    have y := ih (h.filter k)
    rw [stages,pack,List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.add_mul,
      Nat.mul_assoc 8,Nat.mul_left_comm 8 (pack a),←Nat.add_assoc]
    exact y

def part (f : Wire) : Part → Wire
  | .halve => Divider.choose f 2 0
  | .skip => skip f
  | .data b => Divider.choose f 8 (letter b)

def assemble (parts : List Part) := parts.foldl part (fun _ => true)

theorem binary (k : Nat) (f : Wire) :
    (List.replicate k Part.halve).foldl part f=(List.replicate k Part.halve).foldl Divider.applyPart f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.foldl_cons,List.foldl_cons,ih];rfl

theorem input (w : Word) (f : Wire) : (w.map Part.data).foldl part f=stages w f := by
  induction w generalizing f with
  | nil => rfl
  | cons b w ih => rw [List.map_cons,List.foldl_cons,ih,stages];rfl

variable (p : CTS.Program) (w : Word)

def feed := assemble (Divider.parts p w)

theorem seeded : Good p w 0 (feed p w) := by
  have v := Divider.every (Divider.origin p w)
  rw [Divider.origin,←Sieve.scale] at v
  have z := chain w (once v)
  simp only [Good,date,Divider.span,show line p w 0=w from rfl,beginTime,
    Drum.tail,Nat.add_mul,Nat.one_mul,feed,assemble,Divider.parts,List.foldl_append,
    List.foldl_cons,List.foldl_nil,input,binary]
  exact z

theorem space : Divider.origin p w≤seat p w 0 := by
  have f (j : Nat) : j≤(Sieve.field p w).distance j := by
    induction j with
    | zero => omega
    | succ j ih => exact Nat.lt_of_le_of_lt ih (Sieve.strict (Sieve.field p w) (Nat.lt_succ_self j))
  exact Nat.le_trans (Nat.le_add_right _ _) (f (rank p w 0))

end Rule30.TrackChime.Snap
