import Rule30.Crossing.Array

/-!
Three directly set cells select a crossing. The first active receiver
starts at site 0 or 24. The two encounters are 16 ticks apart. A
common site at a common tick reports the selected result, requiring
no external decision about where or when to measure.
-/
namespace Rule30.PhaseReader.Memory.Route
open MovingCounter Packet Plan.Packed

private def awake (s : Bool) : Row := fun i =>
  if i=0 then s else if i=24 then false else bg i

/-- Both tails blank. C at j, A at j+6, S at 0. The second receiver
has a fixed zero at 24. All remaining sites within the patch use 1110. -/
def input (r : Nat) (c a s : Bool) : Row := fun i =>
  if i < sourceSite r ∨ 90 < i then false
  else if i = sourceSite r then c else if i = address (4*r) then a else awake s i

structure Gate (x : Row) (r : Nat) (c a s : Bool) : Prop where
  cross : Crossing x r c a s true
  frontStrip : ∀ i, 0 ≤ i → i ≤ 90 → x i = awake s i

variable {x : Row} {r : Nat} {c a s : Bool}

theorem ready (r : Nat) (c a s : Bool) : Gate (input r c a s) r c a s := by
  have low : address (4*r) ≤ -24 := by unfold address;omega
  have start := show sourceSite r = address (4*r) - 6 from rfl
  have header (i : Int) (lo : 0 ≤ i) (hi : i ≤ 90) :
      input r c a s i = awake s i := by
    rw [input,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  refine ⟨⟨⟨?_,?_,?_⟩,?_⟩,header⟩
  · rw [input,if_neg (by omega),if_neg (by omega),if_pos rfl]
  · intro i gt neg
    rw [input,if_neg (by omega),if_neg (by omega),if_neg (by omega),awake,
      if_neg (by omega),if_neg (by omega)]
  · constructor <;> rw [header _ (by decide) (by decide)] <;> rfl
  · have eq (i : Int) (lo : -6 ≤ i) (hi : i < 0) :
        atSite (input r c a s) (address (4*r)) i = if i = -6 then c else bg i := by
      rw [atSite,input,if_neg (by omega)]
      by_cases e : i = -6
      · rw [if_pos (by omega),if_pos e]
      rw [if_neg (by omega),if_neg (by omega),awake,if_neg (by omega),if_neg (by omega),if_neg e]
      unfold bg background
      rw [show (address (4*r)+i)%4=i%4 by unfold address;omega]
    constructor <;> rw [eq _ (by decide) (by decide)] <;> rfl

/-- The complete pulse train and readout are inside this finite strip. -/
theorem blank (r : Nat) (c a s : Bool) (i : Int)
    (out : i < sourceSite r ∨ 90 < i) : input r c a s i = false := by
  rw [input,if_pos out]

private def strip (s : Bool) : Nat :=
  if s then 0x77777777777777776777777777777777777777777777777777777777777
       else 0x77777777777777776777776777777777777777777777777777777777777

private def stable (s : Bool) : Nat :=
  if s then 0x49a16777777 else 0x6a16eec9a16

private theorem warm (h : Gate x r c a s) (hr : 3 ≤ r) :
    Has (frame x 24) 0 43 (stable s) := by
  have table : ∀ b : Bool, ∀ i : Fin 235,
      (strip b).testBit i.val = awake b (-144+i.val) := by decide +kernel
  have start : Has x (-144) 235 (strip s) := by
    intro i hi
    rw [table s ⟨i,hi⟩]
    change awake s (-144+i) = x (-144+i)
    by_cases neg : -(144:Int)+i < 0
    · rw [h.cross.lane.tape _ (by unfold address;omega) neg]
      unfold awake
      rw [if_neg (by omega),if_neg (by omega)]
    exact (h.frontStrip _ (by omega) (by omega)).symm
  have check : ∀ b : Bool, agree 43 (evolve (strip b) 96) (stable b) = true := by
    decide +kernel
  have e := (start.after (m:=43) 96 (by decide)).replace (Nat.le_refl _) (check s)
  intro i hi
  rw [e i hi,frame]
  rw [show -(144:Int)+↑(96:Nat)+i=0+↑i-2*↑(24:Nat) by omega]

private theorem four_steps (x : Row) (k : Nat) :
    frame x (k+4) = frame (frame x k) 4 := by
  have eq (d : Nat) : frame x (k+d) = frame (frame x k) d := by
    induction d with
    | zero => rw [frame_zero,Nat.add_zero]
    | succ d ih => rw [← Nat.add_assoc,frame_succ,ih,frame_succ]
  exact eq 4

set_option maxHeartbeats 2000000 in
private theorem steady : ∀ b : Bool, ∀ u : Fin 256,
    agree 43 (evolve (join 1 67 (join 1 24 0x777777 (stable b)) u.val) 16)
      (stable b) = true := by decide +kernel

private theorem advance (h : Gate x r c a s) (k : Nat) (hk : k+4 ≤ 8*r)
    (old : Has (frame x k) 0 43 (stable s)) :
    Has (frame x (k+4)) 0 43 (stable s) := by
  have table : ∀ i : Fin 24, (0x777777:Nat).testBit i.val = bg (-24+i.val) := by decide +kernel
  have l : Has (frame x k) (-24) 24 0x777777 := by
    intro i hi
    rw [table ⟨i,hi⟩,← row, before h.cross.lane _ _ (by unfold address;omega) (by omega)]
  let tail := fun i : Nat => frame x k (43+i)
  let u : Fin 256 := ⟨pack tail 8,pack_lt tail 8⟩
  have rgt : Has (frame x k) 43 8 u.val := by
    intro i hi
    change (pack tail 8).testBit i = tail i
    simp [pack_bit,hi]
  have all := (l.append old).append rgt
  have e := (all.after (m:=43) 16 (by decide)).replace (Nat.le_refl _) (steady s u)
  rw [four_steps]
  intro i hi
  rw [e i hi,frame]
  rw [show -(24:Int)+↑(16:Nat)+i=0+↑i-2*↑(4:Nat) by omega]

private theorem stabilized (h : Gate x r c a s) (hr : 3 ≤ r) :
    Has (frame x (8*r)) 0 43 (stable s) := by
  have p (u : Nat) (hu : 24+4*u ≤ 8*r) : Has (frame x (24+4*u)) 0 43 (stable s) := by
    induction u with
    | zero => exact warm h hr
    | succ u prev =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact advance h _ (by omega) (prev (by omega))
  rw [show 8*r=24+4*(2*r-6) by omega]
  exact p _ (by omega)

private def buffer (c a : Bool) := 0x1ddddd9c+c.toNat+64*a.toNat

/-- Selector false takes the first result, selector true the second. -/
def value (c a s : Bool) := if s then (c ^^ a) else !c

theorem nonlinear (c a s : Bool) : value c a s = ((!c) ^^ (s && !a)) := by
  cases c <;> cases a <;> cases s <;> rfl

theorem fixed (h : Gate x r c a s) (hr : 3 ≤ r) :
    front x (32*r+36) (sourceSite r) = value c a s := by
  have tab : ∀ v w : Bool, ∀ i : Fin 30,
      (buffer v w).testBit i.val =
      if i.val = 0 then v else if i.val = 6 then w else decide (i.val%4 ≠ 1) := by
    decide +kernel
  have first : Has (front x (32*r)) (sourceSite r) 30 (buffer c a) := by
    intro i hi
    rw [tab c a ⟨i,hi⟩,last_buffer h.cross _ hi]
  have last : Has (front x (32*r)) (sourceSite r+30) 43 (stable s) := by
    intro i hi
    rw [stabilized h hr _ hi,← row,checkpoint,atSite,
      show 4*(8*r) = 32*r by omega,
      show -(6:Int)*↑(8*r:Nat)+(0+i)=sourceSite r+30+i by unfold sourceSite address;omega]
  have test : ∀ u v w : Bool,
      (evolve (join 1 30 (buffer u v) (stable w)) 36).testBit 0 = value u v w := by
    decide +kernel
  have z := (first.append last).after (m:=1) 36 (by decide) 0 (by decide)
  rw [test,Int.natCast_zero,Int.add_zero] at z
  rw [combine]
  exact z.symm


/-- The first active receiver has X=0. Everything between it and the
stored mode A is undisturbed background. Its high bit can be arbitrary. -/
structure Trigger (x : Row) (r k : Nat) (c a q : Bool) : Prop where
  command : Command (atSite x (address (4*r))) c
  data : x (address (4*r)) = a
  tape : ∀ i, address (4*r) < i → i < 24*↑k → x i = bg i
  marker : Register (atSite x (24*↑k)) false q

variable {k : Nat} {q : Bool}

private theorem one (h : Trigger x r 0 c a q) : Crossing x r c a false q := by
  have eq : atSite x (24*↑(0:Nat)) = x := by funext i; simp [atSite]
  have u := h.marker
  rw [eq] at u
  exact ⟨⟨h.data,fun i lo hi => h.tape i lo (by omega),u⟩,h.command⟩

private theorem pending (h : Trigger x r (k+1) c a q) : Crossing x r c a true true := by
  have low : address (4*r) ≤ -24 := by unfold address; omega
  refine ⟨⟨h.data,fun i lo hi => h.tape i lo (by omega),?_⟩,h.command⟩
  constructor <;> rw [h.tape _ (by omega) (by omega)] <;> rfl

theorem reader_channel (h : Trigger x r k c a q) :
    Channel (atSite x (24*↑k)) (4*r+2*k) a false q := by
  have eq : 24*(k:Int)+address (4*r+2*k) = address (4*r) := by unfold address;omega
  refine ⟨by rw [atSite,eq,h.data],?_,h.marker⟩
  intro i lo hi
  rw [atSite,h.tape _ (by omega) (by omega)]
  unfold bg background
  rw [show (24*(k:Int)+i)%4=i%4 by omega]

/-- One more inactive marker produces exactly one extra write.
The active reader travels 8 physical sites left during those 16 ticks. -/
theorem pass (h : Trigger x r (k+1) c a q) (hr : 0 < r) :
    Trigger (front x 16) r k (a ^^ !c) a q := by
  have z := source_series (pending h) 1 (by omega)
  have inp := z.2.low
  rw [atSite,Int.add_zero] at inp
  have reader := reader_channel h
  have eq : checkpoint (atSite x (24*↑(k+1))) 4 = atSite (front x 16) (24*↑k) := by
    funext i
    rw [checkpoint,atSite,front,shift,atSite,front]
    rw [show (24:Int)*↑(k+1)+(-6*↑(4:Nat)+i+↑(4*4:Nat)) = 24*↑k+i+↑(16:Nat) by omega]
  refine ⟨z.1,inp,?_,?_⟩
  · intro i lo hi
    have p := before reader 4 (i-24*k) (by unfold address at *;omega) (by omega)
    rw [eq,atSite,show (24:Int)*k+(i-24*k)=i by omega] at p
    rw [p]
    unfold bg background
    rw [show (i-24*k)%4=i%4 by omega]
  · have p := approaching reader 4 (by unfold turns; omega)
    rw [eq] at p
    cases q <;> exact p

theorem selected (h : Trigger x r k c a q) (hr : 0 < r) :
    Crossing (front x (16*k)) r (mode c a k) a false q := by
  have walk (u : Nat) (hu : u ≤ k) :
      Trigger (front x (16*u)) r (k-u) (mode c a u) a q := by
    induction u with
    | zero =>
      have eq : front x (16*0)=x := by funext i;simp [front,run]
      rw [eq,Nat.sub_zero,mode]
      exact h
    | succ u ih =>
      have p := ih (by omega)
      rw [show k-u=k-(u+1)+1 by omega] at p
      rw [Nat.mul_succ,combine,mode]
      exact pass p hr
  have z := walk k (Nat.le_refl _)
  rw [Nat.sub_self] at z
  exact one z

def arrival (r k : Nat) := 16*k+32*r+16

/-- Arbitrarily many independently placed selector cells.
A first active marker at position 24k postpones the encounter by 16k
ticks and moves the physical command site 16k positions right. -/
theorem encounter (h : Trigger x r k c a q) (hr : 0 < r) :
    let z := atSite (front x (arrival r k)) (address (4*r))
    Command z (mode c a (k+1)) ∧ Register z (!a) q ∧
      Register (atSite (front x (arrival r k+4)) (sourceSite r))
        (!mode c a k) (q ^^ a) := by
  intro z
  have p := selected h hr
  have z₁ := received p
  have z₂ := consumed p
  rw [checkpoint,← site_eq,← combine,
      show 16*k+4*distance r=arrival r k by rw [distance_eq];unfold arrival;omega] at z₁
  rw [← combine,show 16*k+(4*distance r+4)=arrival r k+4 by rw [distance_eq];unfold arrival;omega] at z₂
  exact ⟨z₁.1,by simpa [z] using z₁.2,by simpa using z₂⟩

theorem active (h : Gate x r c a s) : Trigger x r s.toNat c a true := by
  have lane := h.cross.lane
  have p := h.frontStrip
  refine ⟨h.cross.gate,lane.mode,?_,?_⟩
  · intro i lo hi
    by_cases neg : i < 0
    · exact lane.tape i lo neg
    cases s with
    | false => simp at hi; omega
    | true =>
      change i < 24 at hi
      rw [p i (by omega) (by omega),awake]
      split
      · rename_i e; subst i; rfl
      rw [if_neg (by omega)]
  · cases s with
    | false =>
      have eq : atSite x (24*↑false.toNat)=x := by funext i; simp [atSite]
      rw [eq]
      exact lane.receiver
    | true =>
      constructor <;> rw [atSite,p _ (by decide) (by decide)] <;> rfl

/-- Both choices yield their result on the selected register and
again at one common physical tick. Changing only the first write
reverses the common readout. -/
theorem routed (h : Gate x r c a s) (hr : 3 ≤ r) :
    let t := arrival r s.toNat + 4
    let u := 32*r+36
    let j := sourceSite r
    let altered := edit (run x 4) (j+4) (!(a ^^ !c))
    run x t (j+↑t) = value c a s ∧
    run x u (j+↑u) = value c a s ∧
    run altered (u-4) (j+↑u) = !(value c a s) := by
  intro t u j altered
  have first := (computed h.cross).low
  rw [atSite,Int.add_zero,front] at first
  have diff : Rightmost altered (run x 4) (j+4) := by
    constructor
    · change run x 4 (j+4) = _ at first
      simp [altered,edit,first]
    · intro i hi; simp [altered,edit,Int.ne_of_gt hi]
  have z := (diff.after (u-4)).1
  rw [← run_add,show 4+(u-4)=u by unfold u;omega,show j+4+↑(u-4)=j+↑u by unfold u;omega] at z
  have w : run x u (j+↑u) = value c a s := fixed h hr
  rw [w] at z
  refine ⟨?_,w,(show ∀ b d : Bool, b ≠ d → b = !d by decide) _ _ z⟩
  have low := (encounter (active h) (by omega)).2.2.low
  rw [atSite,Int.add_zero,front] at low
  exact low.trans (by cases s <;> cases a <;> cases c <;> rfl)


/-- The first zero of a prefix of length n, with a trailing zero
sentinel. This index describes the timing. The initializer below
places all selector cells without computing the index. -/
def index (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f (index f n) then n+1 else index f n

theorem first_zero (f : Nat → Bool) (n : Nat) :
    index f n ≤ n ∧ (index f n = n ∨ f (index f n) = false) ∧
    ∀ i, i < index f n → f i = true := by
  induction n with
  | zero => simp [index]
  | succ n ih =>
    rw [index]
    split
    · rename_i yes
      have eq : index f n = n := ih.2.1.resolve_right (by rw [yes];decide)
      refine ⟨Nat.le_refl _,Or.inl rfl,?_⟩
      intro i lt
      by_cases e : i=n
      · rwa [e,← eq]
      exact ih.2.2 i (by omega)
    · rename_i no
      exact ⟨by omega, Or.inr (Bool.eq_false_iff.mpr no),ih.2.2⟩

/-- Each input bit occupies a single distinct cell at 24*i.
The next such position carries a permanent zero sentinel. -/
def program (r n : Nat) (c a : Bool) (f : Nat → Bool) : Row := fun i =>
  if i < sourceSite r ∨ 24*(n:Int)+4 < i then false
  else if i = sourceSite r then c
  else if i = address (4*r) then a
  else if 0 ≤ i ∧ i%24 = 0 then decide (i < 24*(n:Int)) && f (i.toNat/24)
  else bg i

theorem priority (r n : Nat) (c a : Bool) (f : Nat → Bool) :
    Trigger (program r n c a f) r (index f n) c a true := by
  obtain ⟨bound,stop,pre⟩ := first_zero f n
  have low : address (4*r) ≤ -24 := by unfold address;omega
  have start := show sourceSite r = address (4*r) - 6 from rfl
  have raw (i : Int) (lo : address (4*r) < i) (hi : i ≤ 24*(n:Int)+4) :
      program r n c a f i =
        if 0 ≤ i ∧ i%24 = 0 then decide (i < 24*(n:Int)) && f (i.toNat/24) else bg i := by
    rw [program,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  constructor
  · have eq : ∀ i : Int, -6 ≤ i → i < 0 →
        atSite (program r n c a f) (address (4*r)) i =
        atSite (input r c a true) (address (4*r)) i := by
      intro i lo hi
      rw [atSite,atSite,program,input,if_neg (by omega),if_neg
        (show ¬(address (4*r)+i < sourceSite r ∨ 90 < address (4*r)+i) by omega)]
      simp only [if_neg (show ¬ (0 ≤ address (4*r)+i ∧ (address (4*r)+i)%24=0) by omega),
        awake,if_neg (show address (4*r)+i ≠ 0 by omega),if_neg (show address (4*r)+i ≠ 24 by omega)]
    have g := (ready r c a true).cross.gate
    constructor <;> rw [eq _ (by decide) (by decide)]
    · exact g.mode
    · exact g.at5
    · exact g.at4
    · exact g.at3
    · exact g.at2
    · exact g.at1
  · rw [program,if_neg (by omega),if_neg (by omega),if_pos rfl]
  · intro i lo hi
    rw [raw i lo (by omega)]
    split
    · rename_i test
      rw [pre (i.toNat/24) (by omega),decide_eq_true (by omega)]
      unfold bg background
      rw [show i%4=0 by omega]; rfl
    · rfl
  · have guard (i : Int) (lo : 1 ≤ i) (hi : i ≤ 4) :
        atSite (program r n c a f) (24*↑(index f n)) i = bg i := by
      rw [atSite,raw _ (by omega) (by omega),if_neg (by omega)]
      unfold bg background
      rw [show (24*(index f n:Int)+i)%4=i%4 by omega]
    constructor
    · rw [atSite,Int.add_zero,raw _ (by omega) (by omega),if_pos (by omega),
        show (24*(index f n:Int)).toNat/24=index f n by omega]
      rcases stop with eq | clear
      · rw [eq,decide_eq_false (by omega)];rfl
      · rw [clear,Bool.and_false]
    all_goals rw [guard _ (by decide) (by decide)] <;> rfl

theorem addressed (r n : Nat) (c a : Bool) (f : Nat → Bool) (hr : 0 < r) :
    let k := index f n
    let x := program r n c a f
    let t := arrival r k
    let j := sourceSite r
    run x t (j+↑t) = mode c a (k+1) ∧
      run x (t+4) (j+↑(t+4)) = !mode c a k := by
  intro k x t j
  have z := encounter (priority r n c a f) hr
  have command := z.1.mode
  have out := z.2.2.low
  rw [atSite,front,show address (4*r)+(-6)=sourceSite r by unfold sourceSite;omega] at command
  rw [atSite,Int.add_zero,front] at out
  exact ⟨command,out⟩


/-- The receiver can be detected from one ordinary cell sampled every
16 ticks. Its first change is the selected encounter. -/
theorem pending_signal (h : Trigger x r k c a q) (hr : 0 < r)
    (u : Nat) (lt : u < k + 2*r + 1) :
    front x (16*u) (address (4*r)) = a := by
  induction k generalizing u x c with
  | zero =>
    have e := (source_series (one h) u (by omega)).2.low
    rwa [atSite,Int.add_zero] at e
  | succ k ih =>
    cases u with
    | zero => simpa [front,run] using h.data
    | succ u =>
      rw [show 16*(u+1) = 16+16*u by omega, combine]
      exact ih (pass h hr) u (by omega)

theorem detector (r n : Nat) (c a : Bool) (f : Nat → Bool) (hr : 0 < r) :
    let k := index f n
    let x := program r n c a f
    let z := address (4*r)
    let t := arrival r k
    (∀ u : Nat, 16*u < t → run x (16*u) (z+↑(16*u)) = a) ∧
      run x t (z+↑t) = !a := by
  intro k x z t
  have h := priority r n c a f
  constructor
  · intro u hu
    exact pending_signal h hr u (by unfold t arrival k at hu;omega)
  · have e := (encounter h hr).2.1.low
    rw [atSite,Int.add_zero] at e
    exact e

end Rule30.PhaseReader.Memory.Route
