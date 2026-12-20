import Rule30.RingChoicePin
import Rule30.RingChoiceLine
import Rule30.RingChoiceStore

/-!
A word and a separate Boolean input. The word determines only the
position of a single high, at a nonnegative site. One fixed negative
site enables or disables the entire message. At all sufficiently late
epochs, compare two neighboring spacetime cells per bit.
-/
namespace Rule30.RingChoice
open RingScan
set_option Elab.async false
set_option maxHeartbeats 3000000

noncomputable section

structure Gate (k : Nat) where
  src : Port single (16*k)
  js : List Nat
  selected : js.Sublist src.stages
  size : js.length=k
  polarity : Bool
  ready : Filter.Ready (probe single src.site) (probe single (src.site+1))
    (2^(12*(16*k))) js polarity

theorem gate_exists (k : Nat) (p : 0<k) : Nonempty (Gate k) := by
  obtain ⟨g⟩ := existsPort single (16*k) (by omega)
  obtain ⟨j,t,z,b,a⟩ := Filter.prepare g.covers (probe single (g.site+1)) p g.width
  exact ⟨g,j,t,z,b,a⟩

namespace Gate
variable {k : Nat} (g : Gate k)

def ray := g.src.site
def pin : Int := -↑(g.ray+1 : Nat)
def threshold := g.src.horizon 0+1
def atDate (d j : Nat) := date d (Port.lag (s:=single) j)
def times (d : Nat) := g.js.reverse.map (atDate d)

def resident (u : Nat) (w : Data k) :=
  u<2^(12*(16*k)) ∧
    g.js.map (probe single g.ray u)=w.val.reverse.map (!·) ∧
    ∀ j∈g.js,probe single g.ray u j=false → probe single (g.ray+1) u j=g.polarity

theorem encode (w : Data k) : ∃ u,g.resident u w := by
  obtain ⟨u,t,p,q⟩ := g.ready (w.val.reverse.map (!·)) (by simp [w.property,g.size])
  exact ⟨u,t,p,q⟩

def address (w : Data k) := Classical.choose (g.encode w)
def base (w : Data k) := shift single (g.address w)
def command (en : Bool) := g.polarity ^^ !en
def seed (w : Data k) (en : Bool) := Line.edit (g.base w) g.pin (g.command en)
def bit (x : Row) (t : Nat) := !(Line.turn x g.ray t)
def read (x : Row) (d : Nat) := (g.times d).map (g.bit x)

theorem layout (w : Data k) (en : Bool) (i : Int) :
    g.seed w en i=if i=g.pin then g.command en else decide (i=↑(3*g.address w)) := by
  rw [seed,Line.edit,base,one]
  have a : g.pin<0 := by unfold pin;omega
  split
  · rw [decide_eq_false (by omega)];simp
  rfl

theorem order {d : Nat} (l : g.threshold≤d) :
    (g.times d).length=k ∧ (g.times d).Pairwise (·<·) := by
  have s : (g.times d).Sublist (g.src.schedule d) := g.selected.reverse.map _
  exact ⟨by simp [times,g.size],(g.src.order (r:=0) (by unfold threshold at l;omega)).sublist s⟩

theorem memory (w : Data k) {d j : Nat} (l : g.threshold≤d) (a : j∈g.js)
    (i : Nat) (h : i≤1) :
    signal (g.base w) (g.ray+i) (atDate d j)=probe single (g.ray+i) (g.address w) j := by
  have b : g.src.horizon 0≤d := by unfold threshold at l;omega
  have u : g.address w<2^(12*(16*k)) := (Classical.choose_spec (g.encode w)).1
  have p : g.ray+i+3*g.address w<d := by
    unfold threshold Port.horizon Port.location stride at l
    unfold ray
    rw [Nat.mul_one] at l
    omega
  have t := Port.lag_bound g.src b (g.selected.subset a)
  let n := atDate d j
  rw [signal,base,shifted,
    show ↑n-↑(g.ray+i)-↑(3*g.address w:Nat)=(0+↑n-↑(g.ray+i+3*g.address w):Int) by omega]
  exact observe spike d _ _ t p

theorem logic (x y p en : Bool) (l : x=false → y=p) :
    (!(x || (y ^^ (p ^^ !en))))=(!x && en) := by
  cases x <;> cases y <;> cases p <;> cases en <;> first | rfl | contradiction | simp at l

theorem output (w : Data k) (en : Bool) {d j : Nat} (l : g.threshold≤d) (a : j∈g.js) :
    g.bit (g.seed w en) (atDate d j)=
      (!(probe single g.ray (g.address w) j) && en) := by
  have q := (Classical.choose_spec (g.encode w)).2.2 j a
  have f := g.memory w l a 0 (by decide)
  rw [Nat.add_zero] at f
  rw [bit,seed,pin,Line.gate _ _ (Line.changed _ _ _),f,g.memory w l a 1 (by decide)]
  exact logic _ _ _ _ q

theorem execute (w : Data k) (en : Bool) {d : Nat} (l : g.threshold≤d) :
    g.read (g.seed w en) d=w.val.map (· && en) := by
  have h := (Classical.choose_spec (g.encode w)).2.1
  rw [read,times,List.map_map,List.map_reverse]
  have e : g.js.map (g.bit (g.seed w en) ∘ atDate d)=
      (g.js.map (probe single g.ray (g.address w))).map (fun x => !x && en) := by
    rw [List.map_map]
    exact List.map_congr_left (fun j a => g.output w en l a)
  rw [e,address,h]
  simp [List.map_reverse,List.map_map,Function.comp_def]

end Gate
end
end Rule30.RingChoice
