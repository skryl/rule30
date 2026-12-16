import Rule30.DoubleRelayBobbinTrackSoloEnd

/-! A first high in each fixed Track frame identifies its symbol. The resulting end recognizer is bounded by a constant depending on the controller alone. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace End
open Latch (bank enlarge panel)
variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem high : true ∈ bank a c := by
  have e := Latch.body_read a c (l:=.even) (s:=.junk) rfl
  have n : 0<(enlarge a).room c .even :=
    Nat.lt_of_lt_of_le ((enlarge a).capacity_pos c) ((enlarge a).min_room c _)
  have d := congrArg (fun u : Word => u[0]?) e
  dsimp only at d
  rw [pick_at_of_pos (Lane.even.positive (enlarge a).base),Nat.mul_zero,Nat.zero_add,
    Alphabet.payload,if_pos (by rfl)] at d
  change _=(List.replicate ((enlarge a).room c .even) true)[0]? at d
  rw [List.getElem?_replicate,if_pos n] at d
  exact List.mem_iff_getElem?.mpr ⟨_,d⟩

private theorem split {x : Word} (h : true ∈ x) :
    ∃v,x=Z (x.idxOf true) ++ (true::v) := by
  induction x with
  | nil => contradiction
  | cons b x ih =>
    cases b
    · obtain ⟨v,e⟩ := ih (by simpa using h)
      refine ⟨v,?_⟩
      rw [List.idxOf_cons]
      change false::x=Z (x.idxOf true+1) ++ (true::v)
      simp only [Z,List.replicate_succ,List.cons_append,List.cons.injEq,true_and]
      exact e
    exact ⟨x,rfl⟩

def index (s : Sym α) := (enlarge a).place s+(bank a c).idxOf true
def block (s : Sym α) := (enlarge a).block c (bank a c) s

theorem frame_start (s : Sym α) :
    ∃v,block a c s=Z (index a c s) ++ (true::v) := by
  obtain ⟨v,e⟩ := split (high a c)
  refine ⟨v++Z (width c (enlarge a).B s-(enlarge a).place s),?_⟩
  rw [block,Alphabet.block,frame,index,Z_add]
  conv => lhs;rw [e]
  simp only [List.append_assoc,List.cons_append]

def label (i : Nat) :=
  ((enlarge a).symbols.find? (fun s => index a c s == i)).getD Sym.last

theorem decoded (s : Sym α) : label a c (index a c s)=s := by
  unfold label
  cases e : (enlarge a).symbols.find? (fun r => index a c r==index a c s) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp e) _ ((enlarge a).mem_symbols s) (by simp))
  | some y =>
    have d := List.find?_some e
    rw [beq_iff_eq] at d
    unfold index at d
    exact (enlarge a).injective y s (Nat.add_right_cancel d)

def limit := 7+8*((bank a c).length+20*(enlarge a).B)

theorem bound (s : Sym α) : 8*(block a c s).length≤limit a c := by
  have h := width_hi c (enlarge a).B s
  rw [limit,block,Alphabet.block_length]
  omega

def stop : Sym α → Bool
  | .last => true
  | _ => false

def clock : Code where
  limit := limit a c
  prelude := 8*(panel a c []).length
  next i := let s := label a c i
            (stop s,8*(block a c s).length-8*i-1)
  enough := Nat.le_add_right ..
  small := by
    rw [panel,List.length_append,Latch.head_length_bank,limit]
    have e : Latch.rim a c []=[] := by simp [Latch.rim]
    rw [e,List.length_nil]
    omega

end End

end Rule30.DoubleRelay.Bobbin.Track.Solo
