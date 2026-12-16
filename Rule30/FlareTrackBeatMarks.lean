import Rule30.FlareTrackBeatTimed

/-! An exact three-pass packet schedule without materializing the binary controller payload. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Beat
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)
set_option Elab.async false
variable {α : Type} {P u v : Word} {k h j t i : Nat} {a : Alphabet α}
  {c : Controller α} {w : List α}

theorem laterThanFour (e : marks h P u t) : 4<t := by
  obtain ⟨i,g,_,rfl⟩ := e
  cases i with
  | zero => omega
  | succ i => have := positive h P u i;omega

theorem schedule (h : Nat) (P : Word) (l : u.length%2^(k+2)=2^k) (t : Nat) :
    marks h P u t ↔ t=4+spanTime h k ∨
      ∃r,t=spanTime h k+r ∧ marks h P (Select P u k) r := by
  constructor
  · rintro ⟨i,b,g,rfl⟩
    rcases Nat.lt_trichotomy i (k+2) with f|rfl|f
    · exact False.elim (Bool.false_ne_true ((low P l b f).symm.trans g))
    · left;rw [firstClock _ P l]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt f)
    rw [delay P l] at g
    rw [shiftClock _ P l]
    right
    refine ⟨_,?_,j,by omega,g,rfl⟩
    dsimp
    omega
  rintro (rfl|⟨r,rfl,i,b,g,rfl⟩)
  · exact ⟨k+2,by omega,high P l,by rw [firstClock _ P l]⟩
  refine ⟨k+2+i,by omega,by rw [delay P l];exact g,?_⟩
  rw [shiftClock _ P l]
  dsimp
  omega

theorem atStride (a : Alphabet α) (c : Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    {w : List α} {u : Word} (hw : Ready c w) (r : a.Represents c w u)
    (m : (entry c w).stride a.B=2^(k+2)) (z : (entry c w).offset a.B=2^(k+1)) :
    u.length%2^(k+2)=2^k ∧
      (kind c w≠.halt → a.Represents c (step c w) (Select (a.program c) u k)) := by
  obtain ⟨v,p,rfl⟩ := r
  obtain ⟨t,f,g⟩ := trace c (a.extra c) ne hw p
  have d := a.end_offset c f
  rw [m,z] at d
  refine ⟨finish_mod d,fun h => ?_⟩
  have y : Select (a.program c) (a.raw c v) k =
      (a.scan c (entry c w) v).flatMap (emit (a.program c)) := by
    rw [Select,Alphabet.scan,m,z]
  rw [y,a.scan_live c f ((entry_live c w).mpr h),Alphabet.restore]
  exact ⟨_,g h,rfl⟩

theorem three (P : Word) (l : u.length%2^(13+2)=2^13)
    (g : (Select P u 13).length%2^(14+2)=2^14)
    (b : (Select P (Select P u 13) 14).length%2^(11+2)=2^11)
    (e : t≤362) :
    marks 11 P u t ↔ t=125 ∨ t=257 ∨ t=362 := by
  have a : spanTime 11 13=121 := by decide
  have c : spanTime 11 14=132 := by decide
  have d : spanTime 11 11=105 := by decide
  constructor
  · intro f
    rcases (schedule 11 P l t).mp f with f|⟨r,f,x⟩
    · omega
    rcases (schedule 11 P g r).mp x with x|⟨s,x,y⟩
    · omega
    rcases (schedule 11 P b s).mp y with y|⟨v,y,z⟩
    · omega
    have := laterThanFour z
    omega
  intro f
  apply (schedule 11 P l t).mpr
  rcases f with rfl|rfl|rfl
  · exact .inl (by decide)
  · exact .inr ⟨136,by decide,(schedule 11 P g _).mpr (.inl (by decide))⟩
  exact .inr ⟨241,by decide,(schedule 11 P g _).mpr
    (.inr ⟨109,by decide,(schedule 11 P b _).mpr (.inl (by decide))⟩)⟩

end Rule30.DoubleRelay.Bobbin.Track.Beat
