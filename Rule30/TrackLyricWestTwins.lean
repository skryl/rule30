import Rule30.TrackLyricWestReplay
import Rule30.TrackLyricWestCM2
import Rule30.TrackQuorumHalf

/-! Both universal eight-rule compilers admit pairs of inputs with
arbitrarily large common prefixes and opposite termination decisions.
A fixed local test of the current position cannot replace the register
on this path, even if given the epoch and any fixed periodic clock. -/
namespace Rule30.TrackLyric.West.Cuts
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

def cells (n : Nat) := (List.replicate n (some true)).map (Twin.Cell.token Universal.entry)

def initial (n : Nat) := Weave.input (TrackQuorum.Half.segment (Twin.symbols Universal.size)
  (Twin.controller Universal.program) (cells n))

def paired (p : Two.CM.Table) (x y : Nat) :=
  Twin.Fixed.seed (Two.CM.program p) (Two.CM.start p ⟨0,x,y⟩)

private theorem repeatAdd {α : Type} (n d : Nat) (x : α) :
    List.replicate (n+d) x=List.replicate n x++List.replicate d x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,ih,List.cons_append]

theorem common (p : Two.CM.Table) (x y n : Nat) (l : n≤2^Half.amount p x y) :
    cells n <+: Twin.compact (Half.start p x y) := by
  obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le l
  simp only [Twin.compact,Twin.load,Twin.initial,
    show (Half.start p x y).x=Half.amount p x y from rfl,
    show (Half.start p x y).pc=Universal.entry from rfl,r,
    repeatAdd,List.map_append,List.append_assoc]
  exact List.prefix_append _ _

theorem together (p : Two.CM.Table) (x y n : Nat) (a : 0<n) (l : n≤2^Half.amount p x y) :
    initial n <+: paired p x y := by
  change _ <+: Weave.input (Twin.word Universal.program (Half.start p x y))
  obtain ⟨v,b⟩ := common p x y n l
  rw [Twin.word,←b]
  obtain ⟨u,e⟩ := TrackQuorum.Half.extendsSegment (Twin.symbols Universal.size)
    (Twin.controller Universal.program) (cells n) v (by simp [cells,a])
  rw [←e,TrackQuorum.joined]
  exact List.prefix_append _ _

theorem length (n : Nat) : n≤(initial n).length := by
  have h := TrackQuorum.Half.size (Twin.symbols Universal.size)
    (Twin.controller Universal.program) (cells n)
  rw [show (cells n).length=n by simp [cells],Twin.Fixed.base] at h
  rw [initial,Weave.length]
  have e := Nat.le_mul_of_pos_right n (show 0<((Twin.symbols Universal.size).program
      (Twin.controller Universal.program)).length+16*65536 by omega)
  omega

theorem comparable (p : Two.CM.Table) (x y : Nat) : y+1≤2^Half.rank p x y ∧
    y+1≤2^Half.amount p x y := by
  have a := Half.large p x y
  have d : Half.rank p x y≤Half.amount p x y := Nat.log2_le_self _
  have f := Nat.lt_two_pow_self (n:=Half.rank p x y)
  have g := Nat.lt_two_pow_self (n:=Half.amount p x y)
  omega

variable {m : Nat}

theorem fixed (h : 0<m) (w height : Nat) :
    ∃y : Nat,∀test,spot Fixed.source w height m test (TrackQuorum.Half.board Two.CM.example3 1 y)
      ↔ spot Fixed.source w height m test (TrackQuorum.Half.board Two.CM.example3 0 y) := by
  obtain ⟨y,l⟩ := localClip Fixed.source h w height
  have a := TrackQuorum.Half.length (y+1)
  exact ⟨y,l (TrackQuorum.Half.stem (y+1)) (TrackQuorum.Half.tape Two.CM.example3 1 y)
    (TrackQuorum.Half.tape Two.CM.example3 0 y) (by omega)
    (TrackQuorum.Half.common Two.CM.example3 1 y (y+1) (Nat.succ_pos _) (comparable Two.CM.example3 1 y).1)
    (TrackQuorum.Half.common Two.CM.example3 0 y (y+1) (Nat.succ_pos _) (comparable Two.CM.example3 0 y).1)⟩

theorem twin (h : 0<m) (w height : Nat) :
    ∃y : Nat,∀test,spot Twin.Fixed.program w height m test
      ((Queue.code Twin.Fixed.program).row (paired Two.CM.example3 1 y)) ↔
      spot Twin.Fixed.program w height m test
      ((Queue.code Twin.Fixed.program).row (paired Two.CM.example3 0 y)) := by
  obtain ⟨y,l⟩ := localClip Twin.Fixed.program h w height
  have a := length (y+1)
  exact ⟨y,l (initial (y+1)) (paired Two.CM.example3 1 y) (paired Two.CM.example3 0 y) (by omega)
    (together Two.CM.example3 1 y (y+1) (Nat.succ_pos _) (comparable Two.CM.example3 1 y).2)
    (together Two.CM.example3 0 y (y+1) (Nat.succ_pos _) (comparable Two.CM.example3 0 y).2)⟩

theorem noFixed (h : 0<m) (w height : Nat) (test : Nat → Nat → (Fin height → Nat → Bool) → Prop) :
    ¬∀p : Two.CM.Table,∀s : Two.CM.State,Two.CM.Terminates p s ↔ spot Fixed.source w height m
      test (Fixed.encoding.row (Fixed.input (Two.CM.program p) (Two.CM.start p s))) := by
  intro g
  obtain ⟨y,d⟩ := fixed h w height
  have a := d test
  unfold TrackQuorum.Half.board TrackQuorum.Half.tape at a
  rw [←g,←g,Two.CM.example3_result,Two.CM.example3_result] at a
  omega

theorem noTwin (h : 0<m) (w height : Nat) (test : Nat → Nat → (Fin height → Nat → Bool) → Prop) :
    ¬∀p : Two.CM.Table,∀s : Two.CM.State,Two.CM.Terminates p s ↔ spot Twin.Fixed.program w height m
      test (Twin.Fixed.row (Two.CM.program p) (Two.CM.start p s)) := by
  intro g
  obtain ⟨y,d⟩ := twin h w height
  have a := d test
  unfold paired at a
  have f := g Two.CM.example3 ⟨0,1,y⟩
  have b := g Two.CM.example3 ⟨0,0,y⟩
  unfold Twin.Fixed.row at f b
  rw [←f,←b,Two.CM.example3_result,Two.CM.example3_result] at a
  omega

end Rule30.TrackLyric.West.Cuts
