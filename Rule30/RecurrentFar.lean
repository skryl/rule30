import Rule30.RecurrentLoop

/-!
A second recurrent register shares the same left half-line as the
three-site feedback gate. One of its bits appears 350 sites to the
right of the first stored bit. All sixteen phases return.
-/
namespace Rule30.Recurrent.Far
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

abbrev Slot := Fin 16

def pair (g h : Bool) : Slot :=
  if g then if h then 13 else 5 else if h then 9 else 1

def low (s : Slot) : Phase := ⟨s.val%8,by omega⟩
def high (s : Slot) : Bool := decide (6 ≤ s.val ∧ s.val ≤ 13)

def packet (s : Slot) : Nat :=
  [0x70cf3b6e3cdc299fed354ca508c019526352feb62a8e6ce77ea44633cf6994d311915f1f55e5a709df988b2aba26d6334c29bd6c1d82f8c3a0b1eda3a2e84ff26465eaead94da03581c094a5a8c2404ef988f2d24cdcee6,
   0x4c880aca0843d727bcf531898decc572d5db25522714d5d875c87d115487d88ce83f6b5ac814ea82568088e2dc8429679e2f8dbef096b4e37c0cf71b4a6001e56b024707c7327b52d288a06efe29f97e5c39587d746dae6,
   0x42ca13b47fabdc84d189deeb245b017a6bb01f3e2e3bc9b6c6d83dd6672068a634734da8baffa683edfbcb1418bfb9b1c3268500650ae20f400757bdaa44e08bf4dc9efefde30e9bddf49603fed020e7922ebad24cdcee6,
   0x56237783702bf332e8b58334f5070240486c86b34c0fa9ab2546c498d8c339901971d8d3d936b7ecc76482ca2b607e23c853352aee6bc9a99148a603f0692fdfaf3b871fe23d733d26796a356a4a6b0966e3ac7d746dae6,
   0x26b0a3e163aded98a67035fabae80144920d55556709d35f57fcb8c18eba609dacf994d155d63bcee9608abe3480620e6f0fe6952dbfac39c16f03c0b4e2d943f1bfdf770762d8b6ccc4fcfbadfc004ef988f2d24cdcee6,
   0x70e8b8f5a252e98c49bc4e33fc36e927f554af82b34bc587d5b9ae7aa1bd4267ec976a7e1e20272202bc09ee479c187e674eb5ce249d7b54ae1979d61e9435ed7712637fe399b54437f98b3118f3e97e5c39587d746dae6,
   0x341e4d576e706857adb49caa5678a3dc1e1168707d4e531d2ff76025e24f1c1b3d1941e370b62cd4d312b56cf09de574b181a61c6fad12ab5b5e714e92dae0b3927d619165f29ca3085f30cf5035e0e7922ebad24cdcee6,
   0x6340b54cb252ae03612782032960141c6226bc792482d22e80506b6a9345e87b95a830651480fec17d800fae2171310dd818491c53a7ae8da6f5d815c19249422d0b7efe807ca76e2aa85dd2013ccb0966e3ac7d746dae6,
   0x6ef4039a58f091586b97175ee41df0556e375fb9d3fafc1ecc4fc93dced0d527fc984bba9d004f726e708b2aba26d6334c29bd6c1d82f8c3a0b1eda3a2e84ff26465eaead94da03581c094a5a8c2404ef988f2d24cdcee6,
   0x55e937e18945d928dc61809db73cc541d06aab9348231bd856c2765edd5f7f3564c00a2b669635b7346c88e2dc8429679e2f8dbef096b4e37c0cf71b4a6001e56b024707c7327b52d288a06efe29f97e5c39587d746dae6,
   0x532f793c9414df91f2694692fa9a3299a11bdfb8fc9ba1c0325cedfd9b89f906f1d651ad83724be1c198cb1418bfb9b1c3268500650ae20f400757bdaa44e08bf4dc9efefde30e9bddf49603fed020e7922ebad24cdcee6,
   0x6b4b1b4b630feb78f285e565c02621ac1e18c5909147dead30a428aaf3d40d5a999ab42f90f1719c4f3a82ca2b607e23c853352aee6bc9a99148a603f0692fdfaf3b871fe23d733d26796a356a4a6b0966e3ac7d746dae6,
   0x315db69554a079677dca8a5e9ff51741f1c3f58952bdaacb34a1a717753f4eaa73365a31ffd468b5a7b08abe3480620e6f0fe6952dbfac39c16f03c0b4e2d943f1bfdf770762d8b6ccc4fcfbadfc004ef988f2d24cdcee6,
   0x31125c6297fb329f7dc7fd77f3bcbc5f422c10637069fdc4eb4de63d7cbd41dc94021d6117ce2e57e8f409ee479c187e674eb5ce249d7b54ae1979d61e9435ed7712637fe399b54437f98b3118f3e97e5c39587d746dae6,
   0x4ec47213d8062af7d274a391791da842061c7b19635f11cde1bd63d804671bdc6764fbc676288b008122b56cf09de574b181a61c6fad12ab5b5e714e92dae0b3927d619165f29ca3085f30cf5035e0e7922ebad24cdcee6,
   0x105e782d7aaa51af4b4fc9028abceed007b9e810416a3c5c01686046ee770f2b3320a1881723f236afc00fae2171310dd818491c53a7ae8da6f5d815c19249422d0b7efe807ca76e2aa85dd2013ccb0966e3ac7d746dae6][s.val]!

private def plan (s : Slot) := parse ["33133","13333","33331","31333","33133","33331","33331","33313","33331","33331","33313","33331","13333","33331","33331","33313"][s.val]!

structure Running (x : Row) (s : Slot) : Prop where
  base : LeftEq x ground
  data : Has x 0 699 (packet s)

private theorem ok (s : Slot) :
    elapsed (plan s) = 13 ∧
    checkSteps (packet (s+1)) 699 718 (tape (packet s)) (plan s) = true ∧
    agree 102 (packet s) (word (low s)) = true ∧
    (evolve (packet s) 6).testBit 417 = high s ∧
    high (s+1) = (high s ^^ ((state (low s)).1 && (state (low s)).2.1 &&
      mux (state (low s)))) := by
  decide +revert +kernel

def plus (s : Slot) (k : Nat) : Slot := ⟨(s.val+k)%16,by omega⟩

variable {x : Row} {s : Slot} {g h : Bool}

theorem Running.lowReady (r : Running x s) : Ready x (low s) :=
  ⟨r.base,r.data.replace (by decide) (ok s).2.2.1⟩

theorem Running.step (r : Running x s) : Running (turn x) (s+1) :=
  ⟨left r.base,transfer r.base r.data (ok s).1 (ok s).2.1⟩

theorem Running.after (r : Running x s) (k : Nat) : Running (frame x k) (plus s k) := by
  induction k with
  | zero =>
    have z : plus s 0 = s := by apply Fin.ext; unfold plus; simp only; omega
    rwa [frame_zero,z]
  | succ k ih =>
    have a : plus s (k+1) = plus s k + 1 := by
      apply Fin.ext
      change (s.val+(k+1))%16 = ((s.val+k)%16+1)%16
      omega
    rw [frame_step,a]
    exact ih.step

theorem Running.stored (r : Running x s) : run x 6 423 = high s := by
  have p := (ok s).2.2.2.1
  rw [r.data.after (m:=687) 6 (by decide) 417 (by decide)] at p
  exact p

/-- Logical relation on each ordinary turn. A delayed signal path
with single-cell interventions is verified separately. -/
theorem Running.carry (r : Running x s) :
    run (turn x) 6 423 =
      (run x 6 423 ^^ ((register x 0).1 && (register x 0).2.1 && gate x 0)) := by
  rw [r.step.stored,r.stored,r.lowReady.mux,r.lowReady.register,advance_zero]
  exact (ok s).2.2.2.2

/-- At every fourth turn both control sites are high. The computed
gate output and the distant stored bit attain all four pairs. -/
theorem Running.issue (r : Running x (pair g h)) :
    register x 0 = (true,true,g) ∧ gate x 0 = g ∧ run x 6 423 = h := by
  rw [r.lowReady.mux,r.lowReady.register,advance_zero,r.stored]
  cases g <;> cases h <;> decide +kernel

theorem Running.advance (r : Running x (pair g h)) :
    Running (frame x 4) (pair (!g) (h ^^ g)) := by
  have e (u v : Bool) : plus (pair u v) 4 = pair (!u) (v ^^ u) := by decide +revert +kernel
  rw [← e]
  exact r.after 4

theorem Running.repeat (r : Running x s) (k : Nat) : Running (frame x (16*k)) s := by
  have e : plus s (16*k) = s := by
    apply Fin.ext
    unfold plus
    simp only
    omega
  simpa only [e] using r.after (16*k)

theorem Running.visit (r : Running x s) (g h : Bool) :
    ∃ j : Nat, j < 16 ∧ ∀ k : Nat, Running (frame x (j+16*k)) (pair g h) := by
  let j := ((pair g h).val+16-s.val)%16
  refine ⟨j,by unfold j; omega,?_⟩
  intro k
  rw [frame_add]
  have e : plus s j = pair g h := by
    apply Fin.ext
    unfold plus j
    simp only
    omega
  rw [← e]
  exact (r.after j).repeat k

def init (g h : Bool) := seed 699 (packet (pair g h))

theorem initialized (g h : Bool) : Running (init g h) (pair g h) :=
  ⟨seed_left _ _,seed_word _ _⟩

end Rule30.Recurrent.Far
