import Rule30.TrackSpoolForecast

/-!
A fixed finite mask on the selected letters. On a live operation,
one and only one eligible site is high, naming the NEXT control
letter before that letter's command has been started. No input
width, source command, or counter value enters the mask.
-/
namespace Rule30.TrackSpool.Forecast
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Herald (strip depth written)
set_option Elab.async false
set_option maxHeartbeats 730000

variable {α : Type} (a : Alphabet α) (c : Controller α)
  {w : List α} {z u : Word}

def address (x : α) := a.place (.shadow x)
def mask (j : Nat) := a.all.any fun x => decide (address a x=j) && decide (c.kind x≠.halt)
def Silent (f : Nat → Bool) (v : Word) := ∀i,f i=true → v[i]?≠some true

theorem atMask (j : Nat) : mask a c j=true ↔ ∃x,address a x=j ∧ c.kind x≠.halt := by
  simp only [mask,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨x,_,h⟩;exact ⟨x,h⟩
  rintro ⟨x,h⟩;exact ⟨x,a.complete x,h⟩

theorem bound (j : Nat) (h : mask a c j=true) : j<a.B/2 := by
  obtain ⟨x,rfl,_⟩ := (atMask _ _ _).mp h
  exact a.inside _

theorem pin (x : α) (t : List (Sym α)) (j : Nat) (l : j<a.B/2) :
    (a.tape c [true] (.shadow x::t))[j]?=some true ↔ j=address a x := by
  have d : j<(a.block c [true] (.shadow x)).length := by
    rw [Alphabet.block_length,Track.width];omega
  rw [Alphabet.tape_cons,List.getElem?_append_left d,Alphabet.block,Track.frame,address]
  have n := Z_length (a.place (.shadow x))
  by_cases b : j<a.place (.shadow x)
  · rw [List.append_assoc,List.getElem?_append_left (by omega)]
    simp [Z,List.getElem?_replicate,b,Nat.ne_of_lt b]
  rw [List.append_assoc,List.getElem?_append_right (by omega),n]
  by_cases q : j=a.place (.shadow x)
  · rw [q,Nat.sub_self];exact iff_of_true rfl rfl
  rw [List.getElem?_append_right (by simp;omega)]
  simp [Z,List.getElem?_replicate,q]

theorem one {x : α} {xs : List α} (h : Fresh a c (x::xs) z) (j : Nat) (l : j<a.B/2) :
    z[j]?=some true ↔ j=address a x := by
  obtain ⟨y,ys,v,d,_,e⟩ := h
  cases d
  rw [e];exact pin _ _ _ _ _ l

theorem classify (h : Fresh a c w z) :
    Silent (mask a c) z ↔ kind c w=.halt := by
  obtain ⟨x,xs,v,rfl,_,rfl⟩ := h
  change _ ↔ c.kind x=.halt
  constructor
  · intro f
    apply Classical.byContradiction
    intro k
    exact f _ ((atMask a c _).mpr ⟨x,rfl,k⟩) ((pin a c x v _ (a.inside _)).mpr rfl)
  intro e j t u
  have b := (pin a c x v j (bound _ _ _ t)).mp u
  obtain ⟨y,w,d⟩ := (atMask a c j).mp t
  have eq := a.injective (.shadow y) (.shadow x) (w.trans b)
  cases eq
  exact d e

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
include ne

theorem forecast (g : Ready c w) (f : Front a c w u) :
    Silent (mask a c) (strip u) ↔ kind c w=.halt ∨ kind c (Track.step c w)=.halt := by
  have h := (projection a c ne g f).2
  split at h
  next e =>
    obtain ⟨k,r⟩ := h
    rw [r,or_iff_left_of_imp (fun _ => e),iff_true_intro e]
    simp [Silent,Z,List.getElem?_replicate]
  next e =>
    rw [or_iff_right e];exact classify a c h

theorem nextBit (g : Ready c w) (f : Front a c w u) (live : kind c w≠.halt) :
    ∃x xs,Track.step c w=x::xs ∧
      ∀ j<a.B/2,u[2^(depth u+2)*j+2^(depth u+1)]?=some true ↔ j=address a x := by
  have h := (projection a c ne g f).2
  rw [if_neg live] at h
  obtain ⟨x,xs,v,e,p,q⟩ := h
  refine ⟨x,xs,e,?_⟩
  intro j l
  rw [←Herald.retained,q]
  exact pin _ _ _ _ _ l

end Rule30.TrackSpool.Forecast
