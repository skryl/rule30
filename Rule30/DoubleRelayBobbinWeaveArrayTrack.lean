import Rule30.DoubleRelayBobbinWeaveArray
import Rule30.DoubleRelayBobbinTrackTypes

/-! Transfer the address scan and at-most-one broadcast to the
controller's list-valued output, including its readiness conditions. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Index

variable {α : Type}

theorem scan_flatten (c : Track.Controller α) (q : Bool) (u : List α) :
    Track.sweep c q u = (relay c.flag c.output q u).2.flatten := by
  induction u generalizing q with
  | nil => rfl
  | cons z u ih => simp only [Track.sweep,relay,List.flatten_cons,ih]

theorem parity_count (a : α → Bool) (q : Bool) (u : List α) :
    u.foldl (fun p z => p ^^ a z) q=(q ^^ decide ((u.filter a).length%2=1)) := by
  induction u generalizing q with
  | nil => cases q <;> rfl
  | cons z u ih =>
    rw [List.foldl_cons,ih,List.filter_cons]
    cases e : a z with
    | false => simp
    | true =>
      have v : ∀p r : Bool,((p ^^ true) ^^ r)=(p ^^ !r) := by decide
      rw [v,if_pos rfl,List.length_cons]
      have h : (!decide ((u.filter a).length%2=1))=
          decide (((u.filter a).length+1)%2=1) := by
        apply Bool.eq_iff_iff.mpr
        simp
        omega
      rw [h]

theorem count_even (n d : Nat) (x : Nat → α) (c : Track.Controller α)
    (h : ∀i<2^n,c.flag (x i)=active d i) (l : d<n) :
    Track.count c (array (2^n) x)%2=0 := by
  have e := total _ _ _ _ h l
  rw [parity,xorCount,parity_count,Bool.false_xor,decide_eq_false_iff_not] at e
  unfold Track.count
  omega

theorem sweep_full (n d : Nat) (x : Nat → α) (c : Track.Controller α)
    (h : ∀i<2^n,c.flag (x i)=active d i) (l : d<n) :
    Track.sweep c false (array (2^n) x)=
      (array (2^n) (fun i => c.output (!i.testBit d) (x i))).flatten := by
  rw [scan_flatten,relay_power n d _ _ _ h l]

theorem sweep_map (n d : Nat) (x : Nat → α) (c : Track.Controller α) (y : Nat → α)
    (h : ∀i<2^n,c.flag (x i)=active d i) (l : d<n)
    (g : ∀i<2^n,c.output (!i.testBit d) (x i)=[y i]) :
    Track.sweep c false (array (2^n) x)=array (2^n) y := by
  rw [sweep_full n d _ _ h l,array_ext _ _ (fun i => [y i]) g]
  unfold array
  generalize List.range (2^n) = u
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.map_cons,List.flatten_cons,ih];rfl

theorem broadcast (n m : Nat) (x : Nat → α) (c : Track.Controller α) (b : Bool)
    (h : ∀i<n,c.flag (x i)=(decide (i=m) && b)) (l : m<n) :
    (array n x).any c.flag=b ∧ Track.count c (array n x)≤1 :=
  (onehot n m x c.flag b h l).2

theorem kind_array (n : Nat) (x : Nat → α) (c : Track.Controller α) (l : 0<n) :
    Track.kind c (array n x)=c.kind (x 0) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_comm n 1,array,List.range_add,show List.range 1=[0] from rfl]
    rfl

theorem ready_array (n : Nat) (x : Nat → α) (c : Track.Controller α)
    (v : Track.Kind) (l : 0<n) (h : ∀i<n,c.kind (x i)=v)
    (p : v=.prefix → Track.count c (array n x)%2=0)
    (b : v=.broadcast → Track.count c (array n x)≤1) :
    Track.Ready c (array n x) := by
  rw [Track.Ready,kind_array _ _ _ l,h _ l]
  refine ⟨by rw [←List.length_pos_iff,array_length];exact l,?_,p,b⟩
  intro z m
  obtain ⟨i,d,rfl⟩ := List.mem_map.mp m
  exact h _ (List.mem_range.mp d)

end Rule30.DoubleRelay.Bobbin.Weave.Index
