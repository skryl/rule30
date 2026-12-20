import Rule30.RingChoiceTruth

/-!
For arbitrary k a translated high programs k raw conditional toggles.
The two Boolean operands live at separate fixed negative sites.
Each output is one ordinary Rule 30 cell, with no comparison, XOR or
postprocessing by the observer. Both inputs and the program can vary
independently. Dates and the reading ray are fixed for the entire family.
-/
namespace Rule30.RingChoice
open RingScan Box
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section

structure Raw (k : Nat) where
  n : Nat
  port : Port single n
  bank : Bank port k
  sign : Pair.Signs
  adjust : Pair.Realizes bank.value sign

theorem raw_exists (k : Nat) (p : 0<k) : Nonempty (Raw k) := by
  obtain ⟨n,g,⟨r⟩⟩ := bank_exists k
  obtain ⟨s,e⟩ := Pair.calibrate r.value (r.truth p)
  exact ⟨n,g,r,s,e⟩

namespace Raw
variable {k : Nat} (r : Raw k)

def ray := r.port.site+2
def enable : Int := -↑(r.port.site+1:Nat)
def target : Int := -↑r.ray
def first := r.port.epoch
def start (w : Data k) := w.val.map r.sign.code
def program (w : Data k) := Classical.choose (r.bank.marks (r.start w) (by simp [start,w.property]))
def mark (w : Data k) := 3*(r.port.originIndex (r.program w)).val
def seed (w : Data k) (b c : Bool) :=
  r.port.tap (r.program w) (b ^^ r.sign.input) (c ^^ r.sign.target)

def sample (d j : Nat) := r.port.tick d j+r.sign.offset.toNat
def times (d : Nat) := r.bank.ix.map (r.sample d)
def read (x : Row) (d : Nat) := (r.times d).map (signal x r.ray)

theorem distinct (w : Data k) : r.target<r.enable ∧ r.enable<0 ∧ 0≤(↑(r.mark w):Int) := by
  unfold target enable ray
  omega

theorem literal (w : Data k) (b c : Bool) (i : Int) :
    r.seed w b c i=if i=r.target then c ^^ r.sign.target else
      if i=r.enable then b ^^ r.sign.input else decide (i=↑(r.mark w)) :=
  r.port.fixed _ _ _ _

theorem width (d : Nat) : (r.times d).length=k := by simp [times,r.bank.length]

theorem order {d : Nat} (l : r.first≤d) : (r.times d).Pairwise (·<·) := by
  have h := r.port.order (r:=0) (d:=d) (by unfold first Port.epoch at l;omega)
  rw [times,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ r.bank.sorted
  intro i j a b s
  have v (i : Nat) (p : i∈r.bank.ix) : i<(r.port.schedule d).length := by
    rw [r.port.width_eq];exact r.bank.bound _ p
  have u := List.pairwise_iff_getElem.mp h _ _ (v i a) (v j b) s
  simp only [sample,Port.tick,List.getElem?_eq_getElem (v i a),List.getElem?_eq_getElem (v j b),
    Option.getD_some]
  exact Nat.add_lt_add_right u _

theorem code (w : Data k) : r.bank.ix.map (Box.get (r.program w))=r.start w ∧
    ∀j∈r.bank.ix,r.port.pair (r.program w) r.first j=r.bank.value (Box.get (r.program w) j) :=
  Classical.choose_spec (r.bank.marks (r.start w) (by simp [start,w.property]))

theorem operation (w : Data k) (b c : Bool) {j d : Nat} (l : r.first≤d)
    (a : j∈r.bank.ix) :
    signal (r.seed w b c) r.ray (r.sample d j)=
    (r.bank.value (Box.get (r.program w) j) r.sign.offset (b ^^ r.sign.input) ^^ (c ^^ r.sign.target)) := by
  rw [seed,ray,sample,r.port.raw _ _ _ _ l (r.bank.bound _ a),←(r.code w).2 j a]
  rfl

theorem execute (w : Data k) (b c : Bool) {d : Nat} (l : r.first≤d) :
    r.read (r.seed w b c) d=w.val.map (fun v => (v && b) ^^ c) := by
  let op (v : Bool) := r.bank.value v r.sign.offset (b ^^ r.sign.input) ^^ (c ^^ r.sign.target)
  have e : r.read (r.seed w b c) d=(r.bank.ix.map (Box.get (r.program w))).map op := by
    rw [read,times,List.map_map,List.map_map]
    exact List.map_congr_left (fun j a => r.operation w b c l a)
  rw [e,(r.code w).1,start,List.map_map]
  exact List.map_congr_left (fun v _ => r.adjust v b c)

theorem unique (u v : Data k) (h : r.mark u=r.mark v) : u=v := by
  have e : r.seed u true false=r.seed v true false := by
    funext i
    rw [r.literal,r.literal,h]
  have a := r.execute u true false (Nat.le_refl r.first)
  rw [e,r.execute v _ _ (Nat.le_refl _)] at a
  exact Subtype.ext (by simpa using a.symm)

end Raw
end
end Rule30.RingChoice
