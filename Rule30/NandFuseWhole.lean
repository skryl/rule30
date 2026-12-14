import Rule30.NandFuseTriples

/-!
An entire vector of Toffoli targets in one orbit. The control
inputs are both written on a prior sweep. All first triples can
be replaced simultaneously and every later visit uses the new data.
-/
namespace Rule30.NandFuse.Array.Triples
open Pulse Packet BlockReturn

def tail : Three := ⟨false,false,false⟩
def encode (m : Nat) (f : Program) : Program := fun k => if k<m then f k else tail
def code (n : Nat) (f : Program) := encode (slot n+1) (fun k => spread f (k/3))
def tape (n : Nat) (f : Program) := seed (code n f)

theorem fixed (m : Nat) (f : Program) :
    (∀ i < -498*(m:Int), seed (encode m f) i =
      (packet (write tail)).testBit (497-(-i-1).toNat%498)) ∧
    ∀ i ≥ 4, seed (encode m f) i = false := by
  constructor
  · intro i hi
    have hn : i < 0 := by omega
    have ho : encode m f ((-i-1).toNat/498) = tail := by rw [encode,if_neg (by omega)]
    simp only [seed,Machine.initial,hn,if_true,show machine.width=498 by rfl,ho]
    rfl
  intro i hi
  exact blank (encode m f) i (by omega)

variable {i n : Nat}

theorem together (f : Program) (hi : i ≤ n) (phase : Nat) :
    Event (tape n f) (slot i) (date n phase) (f i) := by
  have q := event (code n f) (slot i)
  have eq : code n f (slot i) = f i := by
    rw [code,encode,if_pos (Nat.lt_succ_of_le (slot_le hi)),
      show slot i/3=key i by unfold slot stage;omega,found]
  rw [eq] at q
  have g := common (blank (code n f)) hi phase
  unfold tape
  constructor
  · unfold view
    rw [g _ _ (by unfold site;omega),g _ _ (by unfold site;omega),
      g _ _ (by unfold site;omega)]
    exact q.before
  intro j hj
  exact (q.after j hj).trans (g _ _ (by unfold site;omega)).symm

/-- All three source bits are raw cells on the first sweep. Both
controls change. The resulting triple is read on the next sweep,
and the in-place OR update feeds the final conditional gate. -/
theorem toffoli_array (f : Program) (hi : i ≤ n) (phase : Nat) :
    let s := tape n f
    let a := site (slot i)
    let t := date n phase
    let u := date n (phase+1)
    let v := date n (phase+2)
    let q := view (cell s (t+287)) a
    let g := cell s (u+289)
    view (cell s (t+286)) a = f i ∧ q = write (f i) ∧
    view (cell s (u+287)) a = q ∧ view g a = update q ∧
    mode g a = !(q.q && q.r) ∧
    view (cell s (v+289)) a = view g a ∧
    mode (cell s (v+289)) a = mode g a ∧
    cell s (v+291) a = second (mode g a) (view g a) ∧
    cell s (v+291) a = (q.p ^^ (q.q && q.r)) := by
  have a := together f hi phase
  have b := together f hi (phase+1)
  have c := together f hi (phase+2)
  dsimp only
  rw [a.before,a.all.1,b.all.1,b.all.2.1,b.all.2.2.1,c.all.2.1,c.all.2.2.1,
    c.all.2.2.2,gate]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem arbitrary_array (f : Program) (hi : i ≤ n) (phase : Nat) :
    let s := tape n (fun j => old (f j))
    let a := site (slot i)
    view (cell s (date n phase+287)) a = f i ∧
    cell s (date n (phase+2)+291) a = output (f i) := by
  have e := together (fun j => old (f j)) hi phase
  have h := together (fun j => old (f j)) hi (phase+2)
  have g := And.intro e.all.1 h.all.2.2.2
  rw [encode_all] at g
  exact g

def change (n : Nat) (f v : Program) :=
  scatter (cell (tape n f) (date n 0+287)) (-11) v n

/-- One joint edit at the initial first write. No future edits. -/
theorem persistence (f v : Program) (hi : i ≤ n) (phase : Nat) :
    let s := change n f v
    let a := site (slot i)
    let t := phase*span n
    view s a = v i ∧ view (cell s t) a = v i ∧
    view (cell s (t+2)) a = update (v i) ∧
    mode (cell s (t+2)) a = !((v i).q && (v i).r) ∧
    cell s (t+4) a = output (v i) := by
  have g := together f hi 0
  have q := joint (d:=-11) (Pulse.front (blank (code n f)) (date n 0+287))
    (by decide) (by decide) hi (frame g.after) v phase
  rw [gate] at q
  exact q

/-- Two independent changes on distinct sweeps. If the old controls
were both one the second conditional gate is disabled. In all other
cases the replacement controls determine its OR. -/
theorem changed_twice (f v u : Program) (hi : i ≤ n) (phase later : Nat) :
    let a := site (slot i)
    let s := cell (change n f v) (phase*span n+2)
    let z := scatter s (-11) u n
    view s a = update (v i) ∧ mode s a = !((v i).q && (v i).r) ∧
    view z a = u i ∧
    cell z (later*span n+2) a = second (!((v i).q && (v i).r)) (u i) := by
  exact independent (d:=-11) (Pulse.front (blank (code n f)) (date n 0+287))
    (by decide) (by decide) hi (frame (together f hi 0).after) v u phase later

/-- Even two full replacements in any compact instruction leave
the next instruction register and every unread packet intact. -/
theorem resume {s : Row} {j : Int} {p : Program} (h : machine.Ready s j true p)
    (v u : Three) :
    let m := plant (run s 287) (j-117) v
    let g := plant (run m 2) (j-115) u
    machine.Ready (run g 35) (j-174) true (fun i => p (i+1)) := by
  intro m g
  have eq (k : Int) (le : k ≤ j-171) :
      run g 35 k = run s 324 k := by
    rw [show (324:Nat)=287+2+35 by decide,run_add,run_add]
    apply light_cone
    intro i _ hi
    rw [show g=plant (run m 2) (j-115) u by rfl,untouched _ _ _ _ (by omega) (by omega) (by omega)]
    apply light_cone
    intro l _ hl
    exact untouched _ _ _ _ (by omega) (by omega) (by omega)
  have q := h.next valid
  rw [show j+↑machine.ticks-↑machine.width=j-174 by
    change j+(324:Int)-498=j-174;omega] at q
  constructor
  · intro k hk
    change k < 4 at hk
    rw [eq _ (by omega)]
    exact q.reg k hk
  intro l k hk
  change k < 498 at hk
  rw [eq _ (by change j-174-(498:Int)*(↑l+1)+↑k ≤ j-171;omega)]
  exact q.tape _ _ hk

end Rule30.NandFuse.Array.Triples
