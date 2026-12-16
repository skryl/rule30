import Rule30.TrackTerminalPop

/-! Instrument the existing moving Queue observations. An append of
a nonempty word includes every pop of the end search. The additional
clearances and final comparison do not ask any data-tap questions. -/
namespace Rule30.TrackTerminal
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue
set_option Elab.async false

def Follow (v : View) (q : Panel) (x : Row) (m t : Nat) (z : Word) :=
  if m=0 then t=0 ∧ z=[] else
    ∃ k a e r, Traverse v q x k a z ∧ q.Marks (k+1) (m-2) (q.after x a) e ∧
      q.Restore x k (q.after (q.after x a) e) r ∧ t=a+e+r

def Command (v : View) (size d : Nat) (x : Row) (t : Nat) (z : Word) :=
  let q := Queue.board d x
  ∃j b a e h f, Hear v q x j (some b) a h ∧
    Follow v q (q.after x a) (if b then read size d x j else 0) e f ∧ t=a+e ∧ z=h++f

variable {q : Panel} {x : Row} {j m t : Nat} {v : View} {z : Word}

theorem follow (w : Word) :
    Follow v q (q.deck j w) m t z ↔ q.Extend (q.deck j w) m t ∧
      z=(if m=0 then [] else digits v w++mark v) := by
  rw [Follow,Panel.Extend]
  split
  · rfl
  constructor
  · rintro ⟨k,a,e,r,h,f,g,l⟩
    obtain ⟨b,d⟩ := (traverse w).mp h
    exact ⟨⟨k,a,e,r,b,f,g,l⟩,d⟩
  rintro ⟨⟨k,a,e,r,h,f,g,l⟩,d⟩
  exact ⟨k,a,e,r,(traverse w).mpr ⟨h,d⟩,f,g,l⟩

theorem appended (p : CTS.Program) (j : Nat) (b : Bool) (w : Word) (v : View) :
    reply v (some b)++(if signals (production p j b)=0 then [] else digits v w++mark v)=
      portion v (p:=p) ⟨phase p j,b::w⟩ := by
  have a : written (p:=p) ⟨phase p j,b::w⟩=production p j b := rfl
  simp only [portion,a,emptyCount]
  split
  · rw [List.append_nil];change digit v b=digits v [b]
    rw [digits,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [digits,digits,List.flatMap_cons,List.append_assoc]
  rfl

theorem step (p : CTS.Program) (j : Nat) (b : Bool) (w : Word) :
    Command v p.size (data p).length (install p j (b::w)) t z ↔
      t=cost p j b w ∧ z=portion v (p:=p) ⟨phase p j,b::w⟩ := by
  let q := panel p
  rw [Command,(hardware ..).1]
  constructor
  · rintro ⟨i,c,a,e,h,f,⟨r,d⟩,u,rfl,rfl⟩
    obtain ⟨rfl,g,rfl⟩ := q.uniquePop r (q.symbol j b w)
    cases g
    rw [signal,install,q.advance,follow,q.exactExtension] at u
    rw [u.1,d,u.2,appended]
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  refine ⟨j,b,skip j b,2^(limit (j+3) w)*body (production p j b),
    reply v (some b),_,⟨q.symbol ..,rfl⟩,?_,rfl,(appended p j b w v).symm⟩
  rw [signal,install,q.advance,follow,q.exactExtension]
  exact ⟨rfl,rfl⟩

theorem authentic {p : CTS.Program} {c : CTS.Config p} (s : State c x) (h : c.tape≠[]) :
    Command v p.size (data p).length x t z ↔
      Event p.size (data p).length x false t ∧ z=portion v c := by
  obtain ⟨i,a,rfl⟩ := s
  rcases c with ⟨f,_|⟨b,w⟩⟩
  · contradiction
  dsimp only at a ⊢
  subst f
  rw [step,Queue.step]
  simp

end Rule30.TrackTerminal
