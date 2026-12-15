import Rule30.HiddenTileHollySpanOrbit

/-! Compile one of the paired tests into a single fixed spatial
word. At an empty turn after release it suffices to wait for
phase zero of the repeating controller. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Span
open Ivy.Fifo (Word)
open Fir (view)

def post : Program := fun k => op (phase k)
def reference := pack (deck post 0) 4
def plate : Detector where
  start := -209787
  pattern := List.ofFn fun i : Fin 209305 => run reference 965 (-209787+i.val)
  nonempty := by intro h;have l := congrArg List.length h;rw [List.length_ofFn,List.length_nil] at l;omega

theorem template (x : Row) :
    plate.fires x ↔ ∀j : Int, -209787≤j → j< -482 → x j=run reference 965 j := by
  simp only [Detector.fires,plate,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h j l r
    have e := h ⟨(j+209787).toNat,by rw [List.length_ofFn];omega⟩
    dsimp only at e
    rwa [show (-209787:Int)+↑(j+209787).toNat=j by omega] at e
  intro h i
  have l := i.isLt
  simp only [List.length_ofFn] at l
  exact h _ (by omega) (by omega)

theorem ref : Ready reference post 0 4 := initial post 4

variable {x y : Row} {p : Program} {n k : Nat} {ds : Word} {a b c : Bool}

theorem short (h : plate.fires x) : detector.fires x := by
  rw [fires]
  intro j l r
  rw [(template _).mp h _ (by omega) (by omega)]
  exact (fires _).mp ref.round.shows _ l r

theorem common (g : Ready x p n 4) (h : Ready y p n 4) (j : Int) (l : j< -482) :
    run x 965 j=run y 965 j := by
  have m : Launched (Home.start x) 5752 0 (last (p n) (deck p (n+1))) := g.round.signal
  have s : Launched (Home.start y) 5752 0 (last (p n) (deck p (n+1))) := h.round.signal
  have d : Home.start x (j+790)=Home.start y (j+790) := by
    by_cases q : j+790<0
    · rw [m.2.1 _ q,s.2.1 _ q]
    have z := (m.2.2 (j+790).toNat (by omega)).trans (s.2.2 (j+790).toNat (by omega)).symm
    rwa [show (0:Int)+↑(j+790).toNat=j+790 by omega] at z
  rwa [Home.start,Home.start,view,view,show (-790:Int)+(j+790)=j by omega] at d

theorem prefixTape (p : Program) (n : Nat) (j : Int) (l : -1447≤j) :
    pack (deck p n) 4 j=reference j := by
  rw [reference,pack,pack]
  split
  · rename_i w
    rw [installed p n _ w,installed post 0 _ w,circuit,circuit,Launch,Launch]
    apply batchSame send outgoing w
    intro a u _
    change j+19*↑(25:Nat)≤a at u
    rw [cold,cold]
    split
    · apply Birch.sameUnder _ _ _ _ (by omega)
      intro t q _
      rw [view,view,arm,arm,if_neg (by unfold rail;omega),if_neg (by unfold rail;omega)]
    rfl
  rfl

theorem right (g : Ready x p n 4) (h : plate.fires (run x 965))
    (j : Int) (l : -209787≤j) :
    run (pack (deck p n) 4) 965 j=run reference 965 j := by
  by_cases r : j< -482
  · exact (common (Holly.packed _ _) g j r).trans ((template _).mp h _ l r)
  apply light_cone
  intro k a _
  exact prefixTape _ _ _ (by omega)

theorem second (g : Ready x p n 4) (h : plate.fires (run x 965)) :
    state (maps p) n 4 3=4 := by
  have w : run (pack (deck p n) 4) (mark 3) sensor=run reference (mark 3) sensor := by
    rw [show mark 3=965+208937 by decide,run_add,run_add]
    apply light_cone
    intro j l _
    exact right g h _ (by unfold sensor at l;omega)
  have v : Ready (pack (deck p n) 4) p n 4 := Holly.packed _ _
  rw [v.pulse,ref.pulse,show state (maps post) 0 4 3=4 by decide] at w
  simpa using w

theorem rewind (a b c : Bool) (ds : Word) (k m : Nat) :
    reg a b c ds (k+m)=state (maps (control ds)) k (reg a b c ds k) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show k+(m+1)=k+m+1 by omega,step,ih,state];rfl

theorem Loaded.stop (g : Loaded x a b c ds) (t : Nat) (h : plate.fires (run x t)) :
    ∃k,t=anchor k ∧ source a b c ds k=[] := by
  obtain ⟨k,rfl,e⟩ := (Ready.spatial g _).mp (short h)
  change reg a b c ds k=4 at e
  have v : Ready (orbit x k) (control ds) k 4 := by
    have z := Ready.after g k
    rw [Nat.zero_add] at z
    rw [←e]
    exact z
  rw [anchor,run_add] at h
  refine ⟨k,rfl,(matchPair _ _ _ _ _).mp ⟨e,?_⟩⟩
  rw [rewind,e]
  exact second v h

end Rule30.HiddenTile.Holly.Home.Toggle.Span
