import Rule30.TrackSpoolHeraldDisplay

/-!
The ordinary, unmarked compiler preserves a stronger condition than
Packed. Its first cell is never junk. Each live sweep puts a shadow
of the next leading cell right at the front, before any padding.
-/
namespace Rule30.TrackSpool.Forecast
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin Track
open Herald (strip depth written)
set_option Elab.async false
set_option maxHeartbeats 800000

variable {α : Type} (a : Alphabet α) (c : Controller α)

def Front (w : List α) (u : Word) :=
  ∃s v,Packed true w (s::v) ∧ s≠.junk ∧ u=a.raw c (s::v)

def Fresh (w : List α) (z : Word) :=
  ∃x xs v,w=x::xs ∧ Packed true w (.shadow x::v) ∧ z=a.tape c [true] (.shadow x::v)

variable {w : List α} {u z : Word}

theorem load (h : w≠[]) : Front a c w (a.input c w) := by
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil h
  exact ⟨.cell true x,_,initial (w:=x::xs) h,by simp,rfl⟩

theorem packed (f : Front a c w u) : a.Represents c w u := by
  obtain ⟨s,v,q,_,e⟩ := f
  exact ⟨_,q,e⟩

theorem awake (f : Front a c w u) : w≠[] := a.active c (packed a c f)

theorem restore (h : Fresh a c w z) :
    Front a c w (z.flatMap (emit (a.program c))) := by
  obtain ⟨x,xs,v,rfl,q,rfl⟩ := h
  rw [Alphabet.restore]
  exact ⟨_,_,q,by simp,rfl⟩

theorem firstShadow {s : Sym α} {t v : List (Sym α)} {ex : Extra α} {l : Lane}
    (p : Packed true w (s::v)) (j : s≠.junk) (r : Trace c ex l (s::v) t)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    (live : kind c w≠.halt) :
    ∃y u,t=.shadow y::u := by
  cases p with
  | junk => contradiction
  | @shadow _ x xs _ _ =>
    cases r
    exact ⟨_,_,rfl⟩
  | @cell _ x xs _ _ =>
    cases r
    obtain ⟨y,ys,e⟩ := List.exists_cons_of_ne_nil (ne x (signal c l x) live)
    simp only [expand,parts,e,List.cons_append]
    exact ⟨_,_,rfl⟩

theorem fresh {x : α} {t : List (Sym α)} (p : Packed true w (.shadow x::t)) :
    Fresh a c w (a.tape c [true] (.shadow x::t)) := by
  cases p with
  | shadow h => exact ⟨_,_,_,rfl,.shadow h,rfl⟩

variable (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
include ne

theorem projection (g : Ready c w) (f : Front a c w u) :
    u.length%2^(depth u+2)=2^depth u ∧
      (if kind c w=.halt then ∃n,strip u=Z n else Fresh a c (Track.step c w) (strip u)) := by
  obtain ⟨s,v,p,j,rfl⟩ := f
  obtain ⟨t,r,k⟩ := trace c (a.extra c) ne g p
  obtain ⟨h,e,b⟩ := entry_case a c w
  have m := a.end_offset c r
  rw [e,b] at m
  have q := finish_mod m
  have d : depth (a.raw c (s::v))=h := Switch.Command.exactDepth q
  have y : strip (a.raw c (s::v))=a.scan c (entry c w) (s::v) := by
    rw [strip,d,Alphabet.scan,e,b]
  rw [d,y]
  refine ⟨q,?_⟩
  split
  next l =>
    exact a.scan_stop c r (by rw [entry,l];rfl)
  next l =>
    rw [a.scan_live c r ((entry_live _ _).mpr l)]
    obtain ⟨_,_,rfl⟩ := firstShadow c p j r ne l
    exact fresh a c (k l)

theorem returns (g : Ready c w) (f : Front a c w u) (e : kind c w≠.halt) :
    Front a c (Track.step c w) (written (a.program c) u) := by
  have h := (projection a c ne g f).2
  rw [if_neg e] at h
  exact restore a c h

end Rule30.TrackSpool.Forecast
