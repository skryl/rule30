import Rule30.DoubleLiveTransferReturn
import Rule30.Locality

/-!
The instruction theorem for arbitrary interior data. At any command
boundary one may start with the same two trains and edge and *any*
bits strictly between zero and the rightmost one. No such editing
takes place in a run. This closure supplies a whole initial set for
each of the two transfer loops.
-/
namespace Rule30.Two.Transfer
open Double.Live
open Double (Edge)

variable {s : Config PC} {x y : Row} {b c : Train} {t : Nat}

/-- Replace the positive interior at a common earlier command entry. -/
inductive Free (s : Config PC) : Row → Prop
  | carry {x y : Row} {b c : Train} {r : Int} {t : Nat}
      (hx : Fits x b c) (hy : Fits y b c) (ex : Edge x r) (ey : Edge y r)
      (h : Rel s (run y t)) : Free s (run x t)

theorem Outward.free {i j : Nat} (h : Outward i j x) :
    Free ⟨.drain,i,j⟩ x :=
  Free.carry (t:=0) h.1 (start i j).1 h.2 (start i j).2 (.drain i j 0 (Nat.zero_le _))

theorem Homeward.free {i j : Nat} (h : Homeward i j x) :
    Free ⟨.back (odd i),i,j⟩ (run x 2) := by
  have p := (start 0 (i+j)).turn.after (n:=i) (by omega)
  rw [Nat.zero_add,show i+j-i=j by omega,← run_add,
    show 128+64*i=64*(0+2+i) by omega] at p
  refine Free.carry h.1 p.1 h.2 p.2 ?_
  have v := Rel.back 0 (i+j) i (by omega)
  rw [Nat.zero_add (i+j),show i+j-i=j by omega] at v
  exact v

private theorem west_same (hx : Fits x b c) (hy : Fits y b c) (t : Nat)
    (z : Int) (a : z≤0) : run x t z=run y t z := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, z= -↑n := ⟨(-z).toNat,by omega⟩
  rw [hx.west_at,hy.west_at]

private theorem control_same (hx : Fits x b c) (hy : Fits y b c) (t : Nat) :
    control (run x t)=control (run y t) := by
  rw [control,control,west_same hx hy t 0 (by decide),west_same hx hy t (-66) (by decide),
    west_same hx hy t (-67) (by decide),west_same hx hy t (-95) (by decide)]

private theorem cue_same (hx : Fits x b c) (hy : Fits y b c) (t : Nat) :
    cue (run x t)=cue (run y t) := by
  rw [cue,cue,control_same hx hy t,west_same hx hy t (-121) (by decide)]

theorem Free.label (h : Free s x) : control x=s.pc := by
  cases h with
  | carry hx hy _ _ g => exact (control_same hx hy _).trans (Transfer.label g)

theorem Free.live (h : Free s x) :
    match s.pc with
    | .drain => x (-121)=decide (s.x=0)
    | .back p => x (-121)=(p ^^ decide (0<s.y))
    | _ => True := by
  cases h with
  | carry hx hy _ _ g =>
    rw [west_same hx hy _ (-121) (by decide)]
    exact Transfer.live g

theorem Free.halt (h : Free s x) : (detector false).fires x ↔ stopped program s := by
  cases h with
  | carry hx hy _ _ g => rw [hx.event,← hy.event,halt_signal g]

theorem Free.instruction (h : Free s x) (g : ¬stopped program s) :
    (cue x).1=(step program s).pc ∧ 0<(cue x).2 ∧
    Free (step program s) (run x (cue x).2) ∧
    ∀ u<(cue x).2, ¬(detector false).fires (run x u) := by
  cases h with
  | carry hx hy ex ey p =>
    rw [cue_same hx hy]
    obtain ⟨a,d,f,q⟩ := advance p g
    refine ⟨a,d,?_,?_⟩
    · rw [← run_add] at f ⊢
      exact .carry hx hy ex ey f
    intro u l
    rw [← run_add,hx.event,← hy.event,run_add]
    exact q u l

def freeSimulation : Realizes program (detector false) where
  Rel := Free
  finish := by
    intro s x h g
    exact ⟨0,h.halt.mpr g⟩
  advance := by
    intro s x h g
    obtain ⟨_,d,f,q⟩ := h.instruction g
    exact ⟨_,d,f,q⟩

theorem Free.at_edge (h : Free s x) : Edge x ↑(mark s) := by
  cases h with
  | carry hx hy ex ey p =>
    rw [(Transfer.at_edge p).unique (edge_after ey _)]
    exact edge_after ex _

private theorem same_read (hx : Fits x b c) (hy : Fits y b c) (r t : Nat) :
    read (run x t) r=read (run y t) r := by
  have e (d k : Nat) : count (run x t) d k=count (run y t) d k := by
    unfold count
    congr 1
    funext n
    rw [← run_add,← run_add,hx.emit,hy.emit]
  rw [read,read,control_same hx hy]
  simp only [registers.eq_def,e]

theorem Free.readback {r : Nat} (h : Free s x) (e : Edge x ↑r) : read x r=s := by
  cases h with
  | carry hx hy ex ey p =>
    rw [same_read hx hy]
    apply Transfer.readback p
    rw [e.unique (edge_after ex _)]
    exact edge_after ey _

theorem Free.unique {s' : Config PC} (h : Free s x) (g : Free s' x) : s=s' :=
  (h.readback h.at_edge).symm.trans (g.readback h.at_edge)

private theorem find_congr {f g : Nat → Bool} (fuel : Nat)
    (h : ∀ i<fuel, f i=g i) : find f fuel=find g fuel := by
  induction fuel generalizing f g with
  | zero => rfl
  | succ fuel ih =>
    rw [find,find,h 0 (by omega),ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i a => h _ (by omega))]

/-- At a row of edge r, the register reader needs a finite cone of
radius at most r+120. This includes the four physical control taps. -/
theorem read_congr {r : Nat}
    (h : ∀ i : Int, -↑r-120≤i → i≤↑r+120 → x i=y i) : read x r=read y r := by
  have c : control x=control y := by
    rw [control,control,h 0 (by omega) (by omega),h (-66) (by omega) (by omega),
      h (-67) (by omega) (by omega),h (-95) (by omega) (by omega)]
  have e (d : Nat) (a : d≤184) : count x d (r/64)=count y d (r/64) := by
    apply find_congr
    intro n l
    exact light_cone (fun i u v => h i (by omega) (by omega))
  rw [read,read,c]
  simp only [registers.eq_def,e 121 (by decide),e 184 (by decide)]

/-- Read from a cropped snapshot with any known upper bound on support.
Only the interval from −bound−120 through bound is supplied. -/
theorem Free.cropped {bound : Nat} (h : Free s x)
    (b : ∀ i>↑bound, x i=false)
    (a : ∀ i : Int, -↑bound-120≤i → i≤↑bound → x i=y i)
    (z : ∀ i>↑bound, y i=false) : decode y bound=s := by
  have e := h.at_edge
  have l : mark s≤bound := by
    by_cases g : mark s≤bound
    · exact g
    have u := b ↑(mark s) (by omega)
    rw [e.1] at u
    contradiction
  have u (i : Int) (g : -↑bound-120≤i) : x i=y i := by
    by_cases k : i≤↑bound
    · exact a i g k
    rw [b i (by omega),z i (by omega)]
  have ey : Edge y ↑(mark s) := by
    constructor
    · rw [← u _ (by omega),e.1]
    intro i q
    rw [← u _ (by omega),e.2 _ q]
  rw [decode,locate ey l,← read_congr (r:=mark s) (x:=x) (fun i q _ => u i (by omega)),
    h.readback e]

theorem Free.decoded {bound : Nat} (h : Free s x) (b : ∀ i>↑bound, x i=false) :
    decode x bound=s := h.cropped b (fun _ _ _ => rfl) b

theorem freeValid (i j : Nat) : freeSimulation.Rel ⟨.drain,i,j⟩ (install i j) :=
  (start i j).free

end Rule30.Two.Transfer
