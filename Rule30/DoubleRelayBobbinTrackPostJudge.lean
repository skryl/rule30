import Rule30.DoubleRelayBobbinTrackPostPhase

/-! A single stationary site carries the answer in each selected
receipt. A second stationary site supplies retries and whole
quiet intervals. No claim is made between those intervals. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Wheel
open TrackTriplet (init stream)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def marker (n m : Nat) :=
  Fast.marker (row h) ((log h n).landing+(36181+68144*m))

def high (n : Nat) := run (row h) (log h n).receipt 164=true

theorem receipt (n : Nat) : high h n ↔ Triple (Latch.initial P w) (start h n) := by
  rw [high,(all h n).2.2.2.1.1,qualified]

theorem window (n u : Nat) (l : u≤36181+68144*n) :
    Fast.marker (row h) ((log h n).landing+u) ↔
      Triple (Latch.initial P w) (start h n) ∧ ∃m,u=36181+68144*m := by
  have a := (all h n).2.2.2.1.2 u (by rw [Record.range,count];exact l)
  rw [qualified h n] at a
  exact a

theorem judge (n m : Nat) (l : m≤n) :
    marker h n m ↔ Triple (Latch.initial P w) (start h n) := by
  rw [marker,window _ _ _ (by omega)]
  exact and_iff_left ⟨m,rfl⟩

theorem sound (n m : Nat) (l : m≤n) (a : marker h n m) : H :=
  h.explicit.mp ⟨_,(judge h n m l).mp a⟩

theorem quiet (g : ¬H) (n u : Nat) (l : u≤36181+68144*n) :
    ¬high h n ∧ ¬Fast.marker (row h) ((log h n).landing+u) := by
  rw [receipt,window h _ _ l]
  have q : ¬Triple (Latch.initial P w) (start h n) :=
    fun a=>g (h.explicit.mp ⟨_,a⟩)
  exact ⟨q,fun a=>q a.1⟩

theorem detect (cut : Nat) : (∃n≥cut,∀m≤n,marker h n m) ↔ H := by
  constructor
  · rintro ⟨n,_,g⟩
    exact sound h n n (Nat.le_refl _) (g n (Nat.le_refl _))
  intro g
  obtain ⟨j,v⟩ := h.stable g
  obtain ⟨n,l,i,f⟩ := available h j cut
  refine ⟨n,l,fun m u => (judge h n m u).mpr ?_⟩
  rw [f];exact (v i).2

theorem single (cut : Nat) : (∃n≥cut,high h n) ↔ H := by
  refine Iff.trans ?_ (detect h cut)
  exact exists_congr fun n => and_congr_right fun _ =>
    ⟨fun g m l=>(judge h n m l).mpr ((receipt h n).mp g),
      fun g=>(receipt h n).mpr ((judge h n n (Nat.le_refl _)).mp (g n (Nat.le_refl _)))⟩

theorem rolling (g : H) :
    ∃j,∀n,j+20≤n → ∀m≤n,(marker h n m ↔ n%40=(j+20)%40) := by
  obtain ⟨j,u⟩ := h.arrival.mpr g
  refine ⟨j,?_⟩
  intro n v m l
  have a := rank h n
  have s := phase h n
  have b := (u (fun _ => 0) (start h n-j)).2
  rw [Latch.physical_alarm,Nat.add_sub_of_le (by omega)] at b
  rw [judge _ _ _ l,b]
  omega

theorem veto (n : Nat) (a : high h n) :
    let d := log h n
    ∀i : Int,i=d.site ∨ i=d.site-2 →
      run (d.edit (row h) i) (64360*d.hops) 164=false ∧
      ∀u,u≤d.range → ¬Fast.marker (d.edit (row h) i) (64360*d.hops+482+u) := by
  intro d i l
  have g := (all h n).2
  rw [high,g.2.2.1.1,Bool.and_eq_true] at a
  have t : d.wave (d.edit (row h) i) (64360*d.hops) false := by
    rcases l with rfl|rfl
    · have f := g.2.2.2.1
      rw [a.2,Bool.not_true,Bool.and_false] at f
      exact f
    have f := g.2.2.2.2
    rw [a.1,Bool.not_true,Bool.false_and] at f
    exact f
  exact ⟨t.1,fun u v e => Bool.false_ne_true ((t.2 u v).mp e).1⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Wheel
