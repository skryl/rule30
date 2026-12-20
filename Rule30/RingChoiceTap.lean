import Rule30.RingChoiceGate
import Rule30.RingChoiceUniform

/-!
Program one data ray by a translated high. Compare two possible settings
of a neighboring control input on a third ray. The dependence on the
control changes from one tick to the next exactly when the data is low.
The same finite truth tables return at every sufficiently late epoch.
-/
namespace Rule30.RingChoice
open RingScan Box
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem again {a r m h d e : Nat} {x : Row} (z : ∀ i:Int,↑a<i → x i=false)
    (s : a+r<d) (l : m≤d) (b : d≤e) :
    signal x r (date e m+h)=signal x r (date d m+h) := by
  induction b with
  | refl => rfl
  | @step n p ih =>
    have dn : d≤n := p
    have q := Nat.lt_two_pow_self (n:=n)
    have t := Cascade.prefix_period x a z n (date n m+h) (↑a+↑r) (by omega)
    have u (w : Nat) : Cascade.frame x a w (↑a+↑r)=signal x r w := by
      rw [Cascade.frame,signal]
      congr 1;omega
    rw [u,u] at t
    rw [show date (n+1) m+h=date n m+h+2^n by unfold date;rw [Nat.pow_succ];omega,t,ih]

noncomputable section
abbrev Pair := Bool → Bool → Bool
def Pair.dep (q : Pair) (t : Bool) := q t false ^^ q t true

def Pair.switches (q : Pair) := q.dep false ^^ q.dep true

namespace Port
variable {n : Nat} (g : Port single n)

def originIndex (x : Input n) := g.address ⟨List.ofFn x,by simp⟩
def data (x : Input n) := shift single (g.originIndex x).val
def drive (x : Input n) (b : Bool) :=
  Line.edit (g.data x) (-↑(g.site+1:Nat)) b
def tap (x : Input n) (b c : Bool) :=
  Line.edit (g.drive x b) (-↑(g.site+2:Nat)) c

def epoch := g.horizon 0+3
def tick (d j : Nat) := (g.schedule d)[j]?.getD 0
def pair (x : Input n) (d j : Nat) : Pair := fun h b =>
  signal (g.drive x b) (g.site+2) (g.tick d j+h.toNat)

theorem wide (x : Input n) : 3*(g.originIndex x).val+(g.site+2)<g.epoch := by
  have := (g.originIndex x).isLt
  unfold epoch horizon location stride
  rw [Nat.mul_one]
  omega

theorem fixed (x : Input n) (b c : Bool) (i : Int) :
    g.tap x b c i=if i= -↑(g.site+2:Nat) then c else
      if i= -↑(g.site+1:Nat) then b else decide (i=↑(3*(g.originIndex x).val)) := by
  rw [tap,drive,data,Line.edit,Line.edit,one]
  split
  · rw [if_neg (by omega),decide_eq_false (by omega),Bool.false_xor]
  split
  · rw [decide_eq_false (by omega),Bool.false_xor]
  rfl

theorem reading (x : Input n) {d j : Nat} (a : g.epoch≤d) (v : j<n) :
    signal (g.data x) g.site (g.tick d j)=Box.get x j := by
  have l : g.horizon 0≤d := by unfold epoch at a;omega
  have e : (g.schedule d).map (signal (g.data x) g.site)=List.ofFn x := by
    have t := g.word ⟨List.ofFn x,by simp⟩
    change g.message (g.originIndex x)=List.ofFn x at t
    rw [←t,schedule,List.map_map,List.map_reverse,message]
    apply congrArg List.reverse
    apply List.map_congr_left
    intro r h
    have h' := g.hear l (g.originIndex x).isLt h
    rw [location,Nat.mul_zero,Nat.add_zero] at h'
    exact h'
  have t := congrArg (fun w : Word => w[j]?) e
  have v' : j<(g.schedule d).length := by rw [g.width_eq];exact v
  simpa [Box.get,tick,List.getElem?_eq_getElem v',v] using t

theorem returns (x : Input n) {j d : Nat} (a : g.epoch≤d) (v : j<n) :
    g.pair x d j=g.pair x g.epoch j := by
  funext h b
  have u : ∀i:Int,↑(3*(g.originIndex x).val:Nat)<i → g.drive x b i=false := by
    intro i t
    rw [drive,data,Line.edit,if_neg (by omega),one,decide_eq_false (by omega)]
  have v' : j<g.stages.reverse.length := by rw [List.length_reverse,g.width];exact v
  let k := g.stages.reverse[j]
  have v'' : k∈g.stages := List.mem_reverse.mp (List.getElem_mem v')
  have l := g.lag_bound (r:=0) (d:=g.epoch) (by unfold epoch;omega) v''
  have e (d : Nat) : g.tick d j=date d (lag (s:=single) k) := by
    rw [tick,schedule,List.getElem?_map,List.getElem?_eq_getElem v']; rfl
  rw [pair,pair,e,e]
  exact again u (g.wide x) l a

theorem phase (x : Input n) {j : Nat} (v : j<n) :
    (g.pair x g.epoch j).switches=(!Box.get x j) := by
  have h (b : Bool) : (g.pair x g.epoch j false b ^^ g.pair x g.epoch j true b)=
      (Box.get x j || (signal (g.data x) (g.site+1) (g.tick g.epoch j) ^^ b)) := by
    rw [←g.reading x (Nat.le_refl _) v]
    exact Line.gate g.site _ (Line.changed _ _ _)
  have eq (p : Pair) : p.switches=
      ((p false false ^^ p true false) ^^ (p false true ^^ p true true)) := by
    unfold Pair.switches Pair.dep
    cases p false false <;> cases p true false <;> cases p false true <;> cases p true true <;> rfl
  rw [eq,h,h]
  cases Box.get x j <;> cases signal (g.data x) (g.site+1) (g.tick g.epoch j) <;> rfl

theorem raw (x : Input n) (b c h : Bool) {j d : Nat} (a : g.epoch≤d) (v : j<n) :
    signal (g.tap x b c) (g.site+2) (g.tick d j+h.toNat)=(g.pair x g.epoch j h b ^^ c) := by
  rw [←g.returns x a v]
  have t := (Line.changed (g.drive x b) (-↑(g.site+2:Nat)) c).advance (g.tick d j+h.toNat)
  rw [show -↑(g.site+2:Nat)+↑(g.tick d j+h.toNat)=(↑(g.tick d j+h.toNat)-↑(g.site+2:Nat):Int)
    by omega] at t
  exact t.2

end Port
end
end Rule30.RingChoice
