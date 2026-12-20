import Rule30.TrackSpoolDuoPathFeedback
import Rule30.TrackSpoolDuoStrikePin

/-! The essential forecast high for the next command actually lies
inside the first symbol contribution. It is a live data site in
the subsequent thinning, not an unused panel header. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Hit
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 300000

theorem short {α : Type} (a : Alphabet α) (c : Controller α) (b : α)
    (ne : ∀x v,c.kind x≠.halt → c.output v x≠[])
    {w : List α} {u : Word} (g : Track.Ready c w) (f : Forecast.Front a c w u) :
    Strike.tagIndex a u b < (a.program c).length := by
  have bound : 2^(Herald.depth u+2)≤16*a.B := by
    obtain ⟨s,v,p,_,rfl⟩ := f
    obtain ⟨t,r,_⟩ := trace c (a.extra c) ne g p
    obtain ⟨h,e,b⟩ := entry_case a c w
    have m := a.end_offset c r
    rw [e,b] at m
    have d : Herald.depth (a.raw c (s::v))=h := Switch.Command.exactDepth (finish_mod m)
    rw [d,←e]
    cases Track.entry c w <;> simp only [Lane.stride] <;> omega
  have l : Forecast.address a b<a.B/2 := a.inside _
  have u₀ := a.capacity_min c
  have q := Nat.mul_le_mul bound (show Forecast.address a b+1≤a.capacity c by omega)
  rw [Nat.mul_succ] at q
  have h := Nat.two_pow_pos (Herald.depth u+1)
  have y : 2^(Herald.depth u+2)=2^(Herald.depth u+1)*2 := by rw [Nat.pow_succ]
  rw [Strike.tagIndex,Alphabet.program_length,Alphabet.size]
  omega

variable {n : Nat} (p : Program (Fin n)) (q : Fin n) (g : Bool)

theorem tokenSize (a : Quad.Q) (t : Twin.Token) :
    (Twin.payload p).length ≤ (mask₁ p q g a (.cell true (.token q t))).length := by
  let b := block p q g a.lo (atom (.cell true (.token q t)))
  have e : cells b.2=(fragment p q a.lo t).map (.token (Pair.dest p q g)) :=
    tokenOutput p q g a.lo true t
  have l : b.2≠[] := by
    intro h
    rw [h,cells,List.nil_eq] at e
    unfold fragment Twin.duplicate at e
    split at e
    · contradiction
    dsimp only at e
    split at e <;> contradiction
  obtain ⟨x,v,k⟩ := List.exists_cons_of_ne_nil l
  change (Twin.payload p).length≤(encode p b).length
  rw [encode,k,Alphabet.raw,Alphabet.tape_cons,List.length_append,Alphabet.block_length]
  unfold Twin.payload
  omega

theorem wide {u : Twin.Bank} (l : u≠[]) :
    (Twin.payload p).length≤(prefixWord p q g (left q u)).length := by
  obtain ⟨t,v,rfl⟩ := List.exists_cons_of_ne_nil l
  rw [prefixWord,left,List.map_cons,Track.mark,output,List.length_append]
  exact Nat.le_trans (tokenSize p q g zero t) (Nat.le_add_right _ _)

end Rule30.TrackSpool.Duo.Twins.Path.Hit
