import Rule30.DoubleLiveRouteMuxLayout

/-!
Arbitrary simultaneous-test instructions, one physical output
per bit. The selected label, exit, successor, both current tests
and halt all come from site 3 at the same phase of every slot.
-/
namespace Rule30.Two.Grid.Mux
open Ray (Label State)
open Double.Live
open Triple (Program freeze next done)

variable {m h t n j x y : Nat} {p : Program m} {s : State m} {a : Train}

def observations (p : Program m) (h : Nat) (s : State m) := column (installed p h s)
def Visit (m : Nat) (a : Train) := Triple.Visit m (expand m a)
def label (m : Nat) (a : Train) := number (fun i => a (4+i+1)) (bits m)
def route (m : Nat) (a : Train) :=
  select (fun d => number (fun i => a (lane m d i+1)) (bits m))

theorem visit_iff (p : Program m) (h : Nat) (s : State m) (t n : Nat) :
    Visit m (observations p h s) t n ↔ Triple.Visit m (Triple.observations p h s) t n := by
  rw [Visit,observations,expand_eq]

theorem returns (p : Program m) (h : Nat) (s : State m) (l : t≤h) :
    ∃ n, Visit m (observations p h s) t n := by
  obtain ⟨n,r⟩ := Triple.returns p h s l
  exact ⟨n,(visit_iff _ _ _ _ _).mpr r⟩

theorem tag (g : Triple.Position p h x y t s a) (l : t≤h) : a 0=true := by
  obtain ⟨i,j,c,f⟩ := g
  obtain ⟨u,v⟩ := c.cap l
  have e := Mirror.offset_lt (Mirror.rank_lt u v s.pc) (Mirror.rev t)
  have d : Mirror.offset (layer m h) (Mirror.rev t) (Mirror.rank h i j s.pc)<
      Mirror.pitch m h := by unfold Mirror.pitch;omega
  rw [Triple.atSlot.read f l d (by unfold Triple.length;omega : 0<Triple.length m)]
  simp [Triple.unitAt,e,Triple.fixed,Triple.Lane.out]

theorem direct (r : Visit m (observations p h s) t n) (l : j<span m) :
    Triple.field (Triple.block m (Triple.observations p h s) n) j=
      block m (observations p h s) n (j+1) := by
  have f := ((visit_iff p h s t n).mp r).reached
  have a := tag f.2 f.1
  rw [← expand_eq] at a ⊢
  exact field _ _ _ a l

theorem physical (r : Visit m (observations p h s) t n) (l : j<span m) :
    let v := iterateSource (next p) s t
    run (installed p h s) (96*(length m*n+(j+1))+95) 3=
      Triple.bitAt p v.pc (decide (0<v.x)) (decide (0<v.y)) j := by
  have f := ((visit_iff p h s t n).mp r).reached
  exact (direct r l).symm.trans ((f.2.packet f.1).field l)

theorem report (r : Visit m (observations p h s) t n) :
    let v := iterateSource (next p) s t
    let b := block m (observations p h s) n
    label m b=v.pc.val ∧ b 1=decide (0<v.x) ∧ b 2=decide (0<v.y) ∧
      route m b=exit (freeze p v) v ∧ (b 3=true ↔ done p v) ∧
      (Triple.Last m (Triple.block m (expand m (observations p h s)) n) ↔ t=h) := by
  have f := (visit_iff p h s t n).mp r
  have u := f.reached.2.packet f.reached.1
  have e := Triple.report f
  dsimp only at e ⊢
  rw [direct r (by unfold span;omega : 0<span m),direct r (by unfold span;omega : 1<span m),
    direct r (by unfold span;omega : 2<span m)] at e
  refine ⟨?_,e.2.1,e.2.2.1,?_,e.2.2.2.2.1,?_⟩
  · rw [← e.1]
    exact number_congr (fun _ l => (direct r (by unfold span;omega)).symm)
  · apply select_eq
    intro d l
    exact number_eq (vote_fit _ _ _ _) (fun _ h =>
      (direct r (lane_small l h)).symm.trans (u.wire l h))
  rw [observations,expand_eq]
  exact e.2.2.2.2.2

def sampled (m : Nat) (a : Train) := ∃ t n, Visit m a t n ∧ a (length m*n+3)=true

theorem bounded (p : Program m) (h : Nat) (s : State m) :
    sampled m (observations p h s) ↔ ∃ t, t≤h ∧ done p (iterateSource (next p) s t) := by
  constructor
  · rintro ⟨t,n,v,e⟩
    exact ⟨t,((visit_iff _ _ _ _ _).mp v).reached.1,(report v).2.2.2.2.1.mp e⟩
  rintro ⟨t,l,e⟩
  obtain ⟨n,v⟩ := returns p h s l
  exact ⟨t,n,v,(report v).2.2.2.2.1.mpr e⟩

theorem family (p : Program m) (s : State m) :
    Halts (next p) (done p) s ↔ ∃ h, sampled m (observations p h s) := by
  constructor
  · rintro ⟨k,e⟩
    exact ⟨k,(bounded _ _ _).mpr ⟨k,Nat.le_refl _,e⟩⟩
  rintro ⟨h,g⟩
  obtain ⟨t,_,e⟩ := (bounded _ _ _).mp g
  exact ⟨t,e⟩

end Rule30.Two.Grid.Mux
