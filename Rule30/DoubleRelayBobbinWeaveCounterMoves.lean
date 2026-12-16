import Rule30.DoubleRelayBobbinWeaveCounterProgram
import Rule30.DoubleRelayBobbinWeaveCounterPathDefs
import Rule30.DoubleRelayBobbinWeaveArrayTrack

/-! Every controller operation on a genuine array satisfies its
global preconditions. In particular all prefix passes toggle an even
number of times and all broadcasts have at most one high flag. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter
set_option Elab.async false
variable {Q : Type}

theorem localHalt (p : Program Q) (s : Two.Config Q) (k : Nat)
    (h : Two.stopped p s) : Move (controller p) (encode s k) [] := by
  have a (i : Nat) : (controller p).kind (origin s k i)=.halt := by
    change (if stopping p s.pc then Track.Kind.halt else .localStep)=_
    rw [if_pos ((halting p s).mpr h)]
  rw [encode,pack]
  refine ⟨Index.ready_array _ _ _ .halt (positive k) (fun i _ => a i)
    (by intro;contradiction) (by intro;contradiction),?_⟩
  rw [Track.step,Index.kind_array _ _ _ (positive k),a]

theorem grow (p : Program Q) (s : Two.Config Q) (k : Nat)
    (e : Fits s k) (h : ¬Two.stopped p s) :
    Move (controller p) (encode s k) (pack (k+1) (checked s (k+1))) := by
  have q : ¬stopping p s.pc=true := fun a => h ((halting p s).mp a)
  have a (i : Nat) : (controller p).kind (origin s k i)=.localStep := by
    change (if stopping p s.pc then Track.Kind.halt else .localStep)=_
    rw [if_neg q]
  unfold encode pack
  refine ⟨Index.ready_array _ _ _ .localStep (positive k) (fun i _ => a i)
    (by intro;contradiction) (by intro;contradiction),?_⟩
  rw [Track.step,Index.kind_array _ _ _ (positive k),a,width_double]
  apply Index.expand_map
  intro i _
  change (if stopping p s.pc then [] else double (origin s k i))=_
  rw [if_neg q,growing s k i e]

private theorem one (p : Program Q) (k : Nat) (f g : Nat → Cell Q) (j : Nat) (b : Bool)
    (z : j<width k) (a : ∀i,(controller p).kind (f i)=.broadcast)
    (e : ∀i,(controller p).flag (f i)=(decide (i=j) && b))
    (r : ∀i<width k,(controller p).output b (f i)=[g i]) :
    Move (controller p) (pack k f) (pack k g) := by
  obtain ⟨u,v⟩ := Index.broadcast _ _ f (controller p) b (fun i _ => e i) z
  unfold pack
  refine ⟨Index.ready_array _ _ _ .broadcast (positive k) (fun i _ => a i)
    (by intro;contradiction) (fun _ => v),?_⟩
  rw [Track.step,Index.kind_array _ _ _ (positive k),a]
  exact (congrArg (fun d => (Index.array (width k) f).flatMap ((controller p).output d)) u).trans
    (Index.each _ _ _ _ r)

theorem zeroExit (p : Program Q) (s : Two.Config Q) (k : Nat) (e : Room s k)
    (h : jump (order p s.pc) s=true) :
    Move (controller p) (pack k (checked s k)) (encode (execute (order p s.pc) s) k) :=
  one p k _ _ 0 _ (positive _) (fun _ => rfl) (fun i => firstFlag p s k i e)
    (fun i _ => congrArg (fun v => [v]) (jumpZero _ _ _ i h))

theorem enter (p : Program Q) (s : Two.Config Q) (k : Nat) (e : Room s k)
    (h : jump (order p s.pc) s=false) :
    Move (controller p) (pack k (checked s k))
      (pack k (pending (order p s.pc) s k 0)) :=
  one p k _ _ 0 _ (positive _) (fun _ => rfl) (fun i => firstFlag p s k i e)
    (fun i _ => congrArg (fun v => [v]) (startDigits _ _ _ i h))

theorem partition (p : Program Q) (s : Two.Config Q) (k d : Nat) (l : d<k+1) :
    Move (controller p) (pack k (pending (order p s.pc) s k d))
      (pack k (digit (order p s.pc) s k d)) := by
  let f := pending (order p s.pc) s k d
  have a (i : Nat) : (controller p).kind (f i)=.prefix := rfl
  have e (i : Nat) (_ : i<2^(k+1)) : (controller p).flag (f i)=Index.active d i := rfl
  unfold pack
  refine ⟨Index.ready_array _ _ _ .prefix (positive k) (fun i _ => a i)
    (fun _ => Index.count_even _ _ _ _ e l) (by intro;contradiction),?_⟩
  rw [Track.step,Index.kind_array _ _ _ (positive k)]
  change Track.sweep (controller p) false (Index.array (width k) f)=_
  apply Index.sweep_map _ _ _ _ _ e l
  exact fun i _ => congrArg (fun v => [v]) (digitFound _ _ _ _ i)

theorem distribute (p : Program Q) (s : Two.Config Q) (k d : Nat) :
    Move (controller p) (pack k (digit (order p s.pc) s k d))
      (pack k (compared (order p s.pc) s k d)) :=
  one p k _ _ (address k (chosen (order p s.pc) s)) _ (Index.fit _ _) (fun _ => rfl)
    (fun i => selectFlag p s k d i)
    (fun i _ => congrArg (fun v => [v]) (acceptedDigit _ _ _ _ i))

theorem halfway (k : Nat) : 2^k<width k := by
  have := Nat.two_pow_pos k
  rw [width,Nat.pow_succ];omega

theorem again (p : Program Q) (s : Two.Config Q) (k d : Nat) (l : d<k) :
    Move (controller p) (pack k (compared (order p s.pc) s k d))
      (pack k (pending (order p s.pc) s k (d+1))) := by
  apply one p k _ _ (2^k) false (halfway k) (fun _ => rfl)
  · intro i
    rw [lastFlag p s k d i (by omega),decide_eq_false (show d≠k by omega)]
  exact fun i _ => congrArg (fun v => [v]) (loop _ _ _ _ i)

theorem write (p : Program Q) (s : Two.Config Q) (k : Nat) (e : Room s k)
    (h : jump (order p s.pc) s=false) :
    Move (controller p) (pack k (compared (order p s.pc) s k k))
      (encode (execute (order p s.pc) s) k) := by
  apply one p k _ _ (2^k) true (halfway k) (fun _ => rfl)
  · intro i;rw [lastFlag p s k k i (by omega),decide_eq_true (show k=k from rfl)]
  exact fun i l => congrArg (fun v => [v]) (completed _ _ _ i e h l)

end Rule30.DoubleRelay.Bobbin.Weave.Counter
