import Rule30.WatchHeadSirenOutput

/-! The actual first flag belongs to the first marked command.
The fixed receiver is not used to establish that ordering. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Plan (Target)
open Siren (target encode after)
open CTS (initial next)

abbrev Board (p : Target) (w : Word) :=
  Mount (target p).prog (encode w)

def current (p : Target) (w : Word) (i : Nat) := after (Siren.start p w) i

variable {p : Target} {w : Word} (m : Board p w)

def Issued (i k t : Nat) :=
  ∃ n j b u a r, m.Visit i n ∧ (current p w i).phase=phase (target p).prog j ∧
    (current p w i).tape=b::u ∧ m.deck.row n=m.panelOf.deck j (b::u) ∧
    m.move n a ∧ k=limit (j+3) u+4 ∧ m.Next (n+a) k r ∧ t=n+a+r

theorem produced (i : Nat) (h : (current p w i).tape≠[]) :
    ∃ k t, Issued m i k t := by
  obtain ⟨n,g⟩ := m.existsAt i h
  obtain ⟨j,b,v⟩ := (m.actual g).2
  change m.deck.row n=m.panelOf.deck j (current p w i).tape at v
  cases e : (current p w i).tape with
  | nil => contradiction
  | cons x u =>
    rw [e] at v
    let a := cost (target p).prog j x u
    have stop : m.move n a := by rw [Mount.move,v];exact (m.panelOf.move m.enabled ..).mpr rfl
    have y : m.deck.row (n+a)=m.panelOf.deck (j+3) (u++production (target p).prog j x) := by
      rw [m.deck.add,v]
      exact m.panelOf.result ..
    exact ⟨_,_,n,j,x,u,a,_,g,b,e,v,stop,rfl,(m.fresh y).1,rfl⟩

theorem sense {i k t : Nat} (a : Issued m i k t) :
    m.sensor k t=false ↔ Siren.Output p (current p w i)=Siren.flag := by
  obtain ⟨n,j,b,u,l,r,_,ph,h,v,d,rfl,f,rfl⟩ := a
  rw [Mount.move,v,m.panelOf.move m.enabled] at d
  have jv : m.deck.row (n+l)=m.panelOf.deck (j+3) (u++production (target p).prog j b) := by
    rw [m.deck.add,v,d]
    exact m.panelOf.result ..
  have z := m.fresh jv
  dsimp only at z
  rw [m.uniqueNext f z.1,z.2,Siren.Output,h,ph]
  change decide (body (production (target p).prog j b)/16%2=0)=false ↔
    production (target p).prog j b=Siren.flag
  rw [decide_eq_false_iff_not]
  constructor
  · intro l
    rcases Siren.outputs p (phase (target p).prog j) b with e|⟨u,e⟩
    · exact e
    exact False.elim (l (by rw [production,e,Siren.ordinaryBit]))
  intro g
  rw [g,Siren.markerBit];decide

theorem history {i k t : Nat} (a : Issued m i k t) (b : m.sensor k t=false) :
    ∃ r,4*r≤i ∧ p.marked (after (initial p.prog w) r) := by
  have g := (sense m a).mp b
  have u := Siren.suffix _ _ g
  have h : Siren.Burst (after (Siren.start p w) (i+1)).tape := by rw [Siren.add];exact u
  obtain ⟨r,b,g⟩ := (Siren.onset p w _).mp ((Siren.test ..).mpr h)
  exact ⟨_,by omega,g⟩

theorem atMark {r : Nat} (h : Siren.First p (initial p.prog w) r) :
    (∃ k t, Issued m (4*r) k t ∧ m.sensor k t=false) ∧
    (∀ i<4*r,∀ k t,Issued m i k t → m.sensor k t=true) := by
  obtain ⟨u,_,e,f,_,_⟩ := Siren.generated p w r h
  obtain ⟨k,t,g⟩ := produced m (4*r) (by unfold current;rw [e];exact List.cons_ne_nil _ _)
  refine ⟨⟨_,_,g,(sense m g).mpr ?_⟩,?_⟩
  · unfold current;rw [Siren.Output,e];exact f
  intro i lt k t a
  apply (show ∀ b : Bool,(b=false → False) → b=true by decide)
  intro b
  obtain ⟨r,u,c⟩ := history m a b
  exact h.2 _ (by omega) c

theorem emitted :
    Halts next p.marked (initial p.prog w) ↔
      ∃ i k t, Issued m i k t ∧ m.sensor k t=false := by
  constructor
  · intro h
    obtain ⟨r,f⟩ := (Siren.earliest ..).mp h
    exact ⟨_,(atMark m f).1⟩
  rintro ⟨_,_,_,a,b⟩
  obtain ⟨n,_,g⟩ := history m a b
  exact ⟨n,g⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
