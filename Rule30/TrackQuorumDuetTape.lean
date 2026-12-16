import Rule30.TrackQuorumDuet
import Rule30.DoubleRelayBobbinTrackInputCost

/-! The ordinary Twin compiler starts each bank with 2^n copies
of an X token, then a Y token. The first differing framed bit is at
the location of the next X token's first payload bit. -/
namespace Rule30.TrackQuorum.Duet
open Rotor.Front.Pair.Compass
open Pulse (Word)
open DoubleRelay.Bobbin
open Track (Alphabet Controller Sym Lane Z)
open Weave.Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

theorem initialHigh {α : Type} (a : Alphabet α) (c : Controller α) :
    ∃v : Word,a.program c=true::v := by
  have h := a.read c (l:=.odd) (s:=.junk) rfl
  rw [Lane.addr,show a.place .junk=0 from rfl,Nat.zero_mod,Nat.sub_zero,
    Nat.add_mod_right,Nat.mod_eq_of_lt (Lane.odd.bound a.base)] at h
  change Track.pick (Lane.odd.stride a.B) 0 (a.program c)=List.replicate (a.room c .odd) true at h
  have z : 0<a.room c .odd := by
    have d : Lane.odd.stride a.B ∣ a.size c := (a.sound c).stride _
    exact Nat.div_pos (Nat.le_of_dvd (a.size_pos c) d) (Lane.odd.positive a.base)
  have u := Track.pick_at_of_pos (Lane.odd.positive a.base) 0 (a.program c) 0
  rw [h,Nat.mul_zero,Nat.add_zero,List.getElem?_replicate,if_pos z] at u
  cases e : a.program c with
  | nil => rw [e] at u;contradiction
  | cons b v =>
    simp [e] at u
    exact ⟨v,by rw [u]⟩

variable {n : Nat} (p : Program (Fin n)) (q : Fin n)

def X := Track.Twin.Cell.token q (some true)
def Y := Track.Twin.Cell.token q (some false)

def blockStart (i : Nat) :=
  let a := Track.Twin.symbols n
  let c := Track.Twin.controller p
  a.raw c (Track.mark true (List.replicate (2^i) (X q))) ++ Z (a.place (.cell false (X q)))

theorem nextPayload (b : Bool) :
    let a := Track.Twin.symbols n
    let c := Track.Twin.controller p
    ∃v : Word,a.block c (a.program c) (.cell false (if b then X q else Y q))=
      Z (a.place (.cell false (X q))) ++ (b::v) := by
  dsimp only
  let a := Track.Twin.symbols n
  let c := Track.Twin.controller p
  have d : a.place (.cell false (Y q))=a.place (.cell false (X q))+3 := by
    change 4+3*(9*q.val+1)+0=4+3*(9*q.val+0)+0+3
    omega
  cases b with
  | true =>
    change ∃v : Word,a.block c (a.program c) (.cell false (X q))=
      Z (a.place (.cell false (X q))) ++ (true::v)
    obtain ⟨v,h⟩ := initialHigh a c
    simp only [if_true,Alphabet.block,Track.frame,List.append_assoc,h,List.cons_append]
    exact ⟨_,rfl⟩
  | false =>
    change ∃v : Word,a.block c (a.program c) (.cell false (Y q))=
      Z (a.place (.cell false (X q))) ++ (false::v)
    rw [Alphabet.block,Track.frame,d,Track.Z_add]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩

theorem framePrefix {α : Type} (a : Alphabet α) (c : Controller α)
    (v : List α) (x : α) (u : List α) (l : 0<v.length) :
    ∃t : Word,a.input c (v++x::u)=
      a.raw c (Track.mark true v) ++ a.block c (a.program c) (.cell false x) ++ t := by
  cases v with
  | nil => contradiction
  | cons b v =>
    simp only [Alphabet.input,Alphabet.raw,Track.mark,List.cons_append,List.map_append,
      List.map_cons,Alphabet.tape_cons,Alphabet.tape_append,List.append_assoc]
    exact ⟨_,rfl⟩

theorem cells (i j : Nat) (l : i≤j) :
    ∃v,Track.Twin.compact (⟨q,j,0⟩ : Two.Config (Fin n))=
      List.replicate (2^i) (X q) ++ (if decide (i<j) then X q else Y q)::v := by
  rw [Track.Twin.compact,Track.Twin.load,Track.Twin.initial,List.map_append,List.map_replicate]
  dsimp only
  rw [List.append_assoc]
  rcases Nat.eq_or_lt_of_le l with rfl|g
  · rw [decide_eq_false (by omega),if_neg (by decide : ¬false=true)]
    exact ⟨_,rfl⟩
  rw [decide_eq_true g,if_pos rfl]
  have w : 2^i<2^j := by
    have u := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j from g)
    rw [Nat.pow_succ] at u
    have := Nat.two_pow_pos i
    omega
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 2^i+1≤2^j from w)
  rw [e,Nat.add_assoc]
  have u (t : Nat) : List.replicate (t+(1+k)) (X q)=
      List.replicate t (X q) ++ List.replicate (1+k) (X q) := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ (n:=t),ih,List.cons_append]
  rw [show Track.Twin.Cell.token q (some true)=X q from rfl,u,List.append_assoc,Nat.add_comm 1 k,
    List.replicate_succ,List.cons_append]
  exact ⟨_,rfl⟩

theorem bankPrefix (i j : Nat) (l : i≤j) :
    ∃v : Word,Track.Twin.word p ⟨q,j,0⟩=blockStart p q i ++ (decide (i<j)::v) := by
  obtain ⟨u,e⟩ := cells q i j l
  obtain ⟨v,g⟩ := framePrefix (Track.Twin.symbols n) (Track.Twin.controller p)
    (List.replicate (2^i) (X q)) (if decide (i<j) then X q else Y q) u
      (by rw [List.length_replicate];exact Nat.two_pow_pos _)
  obtain ⟨w,b⟩ := nextPayload p q (decide (i<j))
  simp only [Track.Twin.word,e,g,b,blockStart,List.append_assoc,List.cons_append]
  exact ⟨_,rfl⟩

end Rule30.TrackQuorum.Duet
