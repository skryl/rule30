import Rule30.Crossing.Memory
import Rule30.Packet

/-!
A source and a moving receiver, with four independently initialized
data cells. The source updates its own mode 2r+1 times, with a
16-tick interval. The approaching receiver executes that mode
12 + 32r ticks after the first write. The array repeats indefinitely.
-/
namespace Rule30.PhaseReader.Memory
open MovingCounter Packet Plan.Packed

private def ref (c a : Bool) : Row := fun i =>
  if i = -6 then c else if i = 0 then a else bg i

private def word (c a : Bool) : Nat :=
  0xdddddddddddddddd9c + c.toNat + 64*a.toNat

private theorem packed (c a : Bool) : Has (ref c a) (-6) 72 (word c a) := by
  have tab : ∀ u v : Bool, ∀ i : Fin 72,
      (word u v).testBit i = ref u v (-6+i.val) := by decide +kernel
  exact fun i hi => tab c a ⟨i,hi⟩

def mode (c a : Bool) : Nat → Bool
  | 0 => c
  | k+1 => a ^^ !mode c a k

theorem parity (c a : Bool) (k : Nat) : mode c a (2*k) = c ∧ mode c a (2*k+1) = (a ^^ !c) := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have e : mode c a (2*(k+1)) = c := by
      rw [Nat.mul_succ,mode,ih.2]
      cases c <;> cases a <;> rfl
    exact ⟨e,by rw [mode,e]⟩

private theorem ref_step (c a : Bool) (i : Int) (hi : -6 ≤ i) :
    front (ref c a) 16 i = ref (a ^^ !c) a i := by
  by_cases pos : 0 < i
  · have right (v : Bool) (u : Int) (hu : 0 < u) : ref v a u = bg u := by
      simp [ref,show u ≠ -6 by omega,show u ≠ 0 by omega]
    have eq : front (ref c a) 16 i = front bg 16 i := by
      apply light_cone
      intro k lo _
      exact right c k (by omega)
    rw [eq,show front bg 16 = bg from cycles 2,right _ _ pos]
  have tab : ∀ u v : Bool, agree 7 (evolve (word u v) 16) (word (v ^^ !u) v) = true := by
    decide +kernel
  have h := ((packed c a).after (m:=7) 16 (by decide)).replace (Nat.le_refl _) (tab c a)
  let u := (i+6).toNat
  have hu : (u:Int) = i+6 := by unfold u;omega
  have p := h u (by omega)
  rw [packed (a ^^ !c) a u (by omega),hu,show -6+↑(16:Nat)+(i+6) = i+↑(16:Nat) by omega,
    show -6+(i+6)=i by omega] at p
  exact p.symm

private theorem recur (c a : Bool) (k : Nat) (i : Int) (hi : -6 ≤ i) :
    front (ref c a) (16*k) i = ref (mode c a k) a i := by
  induction k generalizing i with
  | zero => simp [front,run,mode]
  | succ k ih =>
    rw [Nat.mul_succ,combine,mode,← ref_step _ _ _ hi]
    apply light_cone
    intro u lo _
    exact ih u (by omega)

private theorem edges {x : Row} {a : Bool} (h : Command x a) :
    turn x (-2) = (x (-8) ^^ !a) ∧ turn x (-1) = !x (-7) := by
  simp only [turn,run,step,Int.reduceSub,Int.reduceAdd,h.mode,h.at5,h.at4,h.at3,h.at2,h.at1]
  generalize x (-8) = u
  generalize x (-7) = v
  generalize x 0 = w
  generalize x 1 = z
  clear h x
  decide +revert +kernel

private theorem shield {x y : Row} {a : Bool} {s : Int}
    (old : ∀ i, s ≤ i → i < 0 → x i = y i)
    (h : Command x a) (i : Int) (lo : s+6 ≤ i) (hi : i < 0) :
    turn x i = turn y i := by
  have hy : Command y a := by
    constructor <;> rw [← old _ (by omega) (by decide)]
    · exact h.mode
    · exact h.at5
    · exact h.at4
    · exact h.at3
    · exact h.at2
    · exact h.at1
  rcases show i = -1 ∨ i = -2 ∨ i ≤ -3 by omega with e|e|e
  · subst i
    rw [(edges h).2,(edges hy).2,old _ (by omega) (by decide)]
  · subst i
    rw [(edges h).1,(edges hy).1,old _ (by omega) (by decide)]
  apply light_cone
  intro j lower upper
  exact old j (by omega) (by omega)

def distance (r : Nat) := turns (4*r) + 1
def sourceSite (r : Nat) := address (4*r) - 6

theorem distance_eq (r : Nat) : distance r = 8*r+4 := by unfold distance turns; omega

theorem site_eq (r : Nat) : address (4*r) = -6*(↑(distance r):Int) := by
  rw [place,distance,Int.natCast_add,Int.natCast_one]

structure Crossing (x : Row) (r : Nat) (c a p q : Bool) : Prop where
  lane : Channel x (4*r) a p q
  gate : Command (atSite x (address (4*r))) c

variable {x : Row} {r : Nat} {c a p q : Bool}

theorem source_input (h : Crossing x r c a p q) :
    Register (atSite x (address (4*r))) a true := by
  have bg_eq (i : Int) : bg (address (4*r)+i) = bg i := by
    unfold bg background
    rw [show (address (4*r)+i)%4=i%4 by unfold address; omega]
  constructor
  · simpa [atSite] using h.lane.mode
  all_goals
    unfold atSite
    rw [h.lane.tape _ (by omega) (by unfold address;omega),bg_eq]
    rfl

theorem computed (h : Crossing x r c a p q) :
    Register (atSite (front x 4) (sourceSite r)) (a ^^ !c) a := by
  have z := (source_input h).act h.gate
  have e : turn (atSite x (address (4*r))) = atSite (front x 4) (sourceSite r) := by
    funext i
    rw [turn,shift,atSite,front,sourceSite]
    congr 1
    omega
  rw [e] at z
  cases a <;> exact z

private def comparison (r : Nat) (c a : Bool) : Row :=
  fun i => ref c a (i-address (4*r))

private theorem agree_reader (h : Crossing x r c a p q) (k : Nat) (hk : k ≤ distance r)
    (i : Int) (lo : sourceSite r + 6*k ≤ i) (hi : i < 0) :
    frame x k i = frame (comparison r c a) k i := by
  induction k generalizing i with
  | zero =>
    rw [frame_zero,frame_zero,comparison,ref]
    unfold sourceSite at lo
    split
    · rename_i eq
      rw [show i = address (4*r)+(-6) by omega]
      exact h.gate.mode
    split
    · rename_i eq
      rw [show i = address (4*r) by omega]
      exact h.lane.mode
    have b (u : Int) (hu : 1 ≤ u) (hu' : u ≤ 5) :
        x (sourceSite r+u) = bg (sourceSite r+u) := by
      have g := h.gate
      have same : bg (sourceSite r+u) = bg (-6+u) := by
        unfold bg background sourceSite
        rw [show (address (4*r)-6+u)%4=(-6+u)%4 by unfold address;omega]
      rw [same,sourceSite,show address (4*r)-6+u=address (4*r)+(-6+u) by omega]
      rcases show u=1 ∨ u=2 ∨ u=3 ∨ u=4 ∨ u=5 by omega with e|e|e|e|e <;> subst u
      · exact g.at5
      · exact g.at4
      · exact g.at3
      · exact g.at2
      · exact g.at1
    rw [show bg (i-address (4*r)) = bg i by
      unfold bg background; rw [show (i-address (4*r))%4=i%4 by unfold address;omega]]
    by_cases pos : address (4*r) < i
    · exact h.lane.tape i pos hi
    have u := b (i-sourceSite r) (by unfold sourceSite;omega) (by unfold sourceSite;omega)
    rwa [show sourceSite r+(i-sourceSite r)=i by omega] at u
  | succ k ih =>
    rw [frame_succ,frame_succ]
    have z := instruction h.lane k (by unfold distance at hk;omega)
    rw [row] at z
    exact shield (ih (by omega)) z i (by omega) hi

private theorem read_ref (h : Crossing x r c a p q) (k : Nat) (hk : k ≤ 2*r+1)
    (i : Int) (lo : -6 ≤ i) (hi : address (4*r)+i+6*↑(4*k:Nat) < 0) :
    atSite (front x (16*k)) (address (4*r)) i = ref (mode c a k) a i := by
  have e : 4*k ≤ distance r := by rw [distance_eq];omega
  have z := agree_reader h (4*k) e _ (by unfold sourceSite;omega) hi
  have eq : comparison r c a = atSite (ref c a) (-address (4*r)) := by
    funext j
    unfold comparison atSite
    congr 1
    omega
  rw [eq,← row,← row,checkpoint,checkpoint,atSite,atSite,
    show -(6:Int)*↑(4*k:Nat)+(address (4*r)+i+6*↑(4*k:Nat))=address (4*r)+i by omega,
    show 4*(4*k)=16*k by omega] at z
  rw [atSite,z,front,shift,show -address (4*r)+(address (4*r)+i+↑(16*k))=i+↑(16*k) by omega]
  exact recur c a k i lo

/-- The instruction reappears with its previous output as its new mode. -/
theorem source_series (h : Crossing x r c a p q) (k : Nat) (hk : k ≤ 2*r) :
    let z := atSite (front x (16*k)) (address (4*r))
    Command z (mode c a k) ∧ Register z a true := by
  intro z
  have eq (i : Int) (lo : -6 ≤ i) (hi : i ≤ 4) : z i = ref (mode c a k) a i :=
    read_ref h k (by omega) i lo (by unfold address;omega)
  constructor <;> constructor <;> rw [eq _ (by decide) (by decide)] <;> rfl


/-- At the final ordinary source checkpoint, thirty cells remain
between the command and the approaching receiver. -/
theorem last_buffer (h : Crossing x r c a p q) (i : Nat) (hi : i < 30) :
    front x (32*r) (sourceSite r+i) =
      if i=0 then c else if i=6 then a else decide (i%4 ≠ 1) := by
  have z := read_ref h (2*r) (by omega) (-6+i) (by omega)
    (by unfold address;omega)
  rw [atSite, show 16*(2*r)=32*r by omega,
      show address (4*r)+(-6+(i:Int))=sourceSite r+i by unfold sourceSite;omega,
      (parity c a r).1] at z
  rw [z,ref]
  by_cases e : i=0
  · subst i; rfl
  by_cases g : i=6
  · subst i; rfl
  rw [if_neg (by omega),if_neg (by omega),if_neg e,if_neg g]
  unfold bg background
  split <;> try split
  all_goals simp <;> omega

/-- The low output at each source checkpoint is the next mode. -/
theorem compute_series (h : Crossing x r c a p q) (k : Nat) (hk : k ≤ 2*r) :
    Register (atSite (front x (16*k+4)) (sourceSite r)) (mode c a (k+1)) a := by
  obtain ⟨u,v⟩ := source_series h k hk
  have z := v.act u
  have e : turn (atSite (front x (16*k)) (address (4*r))) =
      atSite (front x (16*k+4)) (sourceSite r) := by
    funext i
    rw [turn,shift,atSite,combine,front,sourceSite]
    congr 1
    omega
  rw [e] at z
  rw [mode]
  cases a <;> exact z

theorem received (h : Crossing x r c a p q) :
    Command (checkpoint x (distance r)) (a ^^ !c) ∧
    Register (checkpoint x (distance r)) (p ^^ !a) q := by
  have e (i : Int) (lo : -6 ≤ i) (hi : i < 0) :
      checkpoint x (distance r) i = ref (a ^^ !c) a i := by
    rw [checkpoint,← site_eq,show 4*distance r = 16*(2*r+1) by rw [distance_eq];omega,
      read_ref h _ (Nat.le_refl _) i lo (by unfold address;omega),(parity c a r).2]
  constructor
  · constructor <;> rw [e _ (by decide) (by decide)] <;> rfl
  · rw [checkpoint,distance,Nat.mul_succ,← show address (4*r) = -6*(↑(turns (4*r)+1):Int)
        from site_eq r]
    exact read h.lane

theorem consumed (h : Crossing x r c a p q) :
    Register (atSite (front x (4*distance r+4)) (sourceSite r))
      (p ^^ !c) (q ^^ p ^^ a) := by
  have z := (received h).2.act (received h).1
  rw [row,← frame_succ,← row,checkpoint,Nat.mul_succ] at z
  rw [show -(6:Int)*↑(distance r+1)=sourceSite r by unfold sourceSite;rw [site_eq];omega] at z
  cases p <;> cases q <;> cases a <;> cases c <;> exact z

/-- In each launch the source uses two direct inputs C and A.
The receiver gets two independent data inputs P and Q. -/
theorem parallel (r n i cycle : Nat) (values : Nat → Data) (lt : i < n) :
    let v := values i
    Crossing (launch (4*r) n i cycle values) r v.origin v.mode v.low v.high := by
  intro v
  refine ⟨bank _ _ _ _ _ lt,?_⟩
  have e := launch_cells (4*r) n i cycle values lt
  have eq (j : Int) (lo : -6 ≤ j) (hi : j < 0) :
      atSite (launch (4*r) n i cycle values) (address (4*r)) j =
        if j = -6 then v.origin else bg j := by
    rw [atSite,e _ (by omega) (by unfold address; omega),cells,
      if_neg (by omega),if_neg (by unfold address;omega : address (4*r)+j ≠ 0),
      if_neg (by unfold address;omega : address (4*r)+j ≠ 4)]
    rw [show bg (address (4*r)+j)=bg j by
      unfold bg background;rw [show (address (4*r)+j)%4=j%4 by unfold address;omega]]
    by_cases z : j = -6
    · subst j; rw [if_pos (by omega),if_pos rfl]
    · rw [if_neg (by omega),if_neg z]
  constructor <;> rw [eq _ (by decide) (by decide)] <;> rfl

/-- The exact physical command, computed output, later command, and
receiver outputs for every channel and every pass in one global orbit. -/
theorem signal (r n i cycle : Nat) (values : Nat → Data) (lt : i < n) :
    let x := array (4*r) n values
    let s := start (4*r) i + sourceSite r
    let t := period (4*r) n*cycle
    let u := t+4*distance r
    let v := values i
    let d := v.mode ^^ !v.origin
    run x t (s+↑t) = v.origin ∧
    run x (t+4) (s+↑(t+4)) = d ∧
    run x u (s+↑u) = d ∧
    run x (u+4) (s+↑(u+4)) = (v.low ^^ !v.origin) ∧
    run x (u+4) (s+↑(u+4)+4) = (v.high ^^ v.low ^^ v.mode) := by
  intro x s t u v d
  have h := parallel r n i cycle values lt
  have first := h.gate.mode
  rw [atSite,launch,atSite,front] at first
  have next := (computed h).low
  rw [atSite,Int.add_zero,launch,local_front] at next
  have mode := (received h).1.mode
  rw [checkpoint,atSite,show -(6:Int)*distance r+(-6) = sourceSite r by
    unfold sourceSite;rw [site_eq];omega,launch,local_front] at mode
  have last := (consumed h).low
  have high := (consumed h).high
  rw [atSite,Int.add_zero,launch,local_front,← Nat.add_assoc] at last
  rw [atSite,launch,local_front,← Nat.add_assoc] at high
  rw [show start (4*r) i+(sourceSite r+4)+↑(period (4*r) n*cycle+4*distance r+4) =
      start (4*r) i+sourceSite r+↑(period (4*r) n*cycle+4*distance r+4)+4 by omega] at high
  refine ⟨?_,next,mode,last,high⟩
  change run x t (start (4*r) i+(address (4*r)+(-6))+↑t) = v.origin at first
  rw [show s=start (4*r) i+(address (4*r)+(-6)) by unfold s sourceSite; omega]
  exact first

/-- Editing a single earlier physical cell reverses any later command
on that ray. Both receiver operands and all separators remain unchanged. -/
theorem intervene {x : Row} {s : Int} {t u : Nat} (le : t ≤ u)
    (h : Command (atSite (front x u) (s+6)) c)
    (p : Register (atSite (front x u) (s+6)) a b) :
    let altered := edit (run x t) (s+↑t) (!(run x t (s+↑t)))
    let reader := atSite (run altered (u-t)) (s+↑u+6)
    Command reader (!c) ∧ Register reader a b ∧
      Register (turn reader) (a ^^ c) (b ^^ !a) := by
  intro altered reader
  have f : Rightmost altered (run x t) (s+↑t) := by
    constructor
    · simp [altered,edit]
    · intro j gt; simp [altered,edit,Int.ne_of_gt gt]
  have z := f.after (u-t)
  rw [← run_add,Nat.add_sub_of_le le,show s+↑t+↑(u-t)=s+↑u by omega] at z
  have eq (i : Int) (hi : -6 < i) :
      reader i = atSite (front x u) (s+6) i := by
    unfold reader atSite front
    rw [show s+↑u+6+i=s+6+i+↑u by omega]
    exact z.2 _ (by omega)
  have r : Register reader a b := by
    constructor <;> rw [eq _ (by decide)]
    · exact p.low
    · exact p.at1
    · exact p.at2
    · exact p.at3
    · exact p.high
  have q : Command reader (!c) := by
    constructor
    · have b := h.mode
      rw [atSite,front,show s+6+(-6)=s by omega] at b
      unfold reader atSite
      rw [show s+↑u+6+(-6)=s+↑u by omega,← b]
      exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ z.1
    all_goals rw [eq _ (by decide)]
    · exact h.at5
    · exact h.at4
    · exact h.at3
    · exact h.at2
    · exact h.at1
  exact ⟨q,r,by simpa using r.act q⟩

/-- Any of the 2r+1 source writes controls the receiver. Only the
chosen low output is changed in this diagnostic run. -/
theorem after_edit (h : Crossing x r c a p q) (k : Nat) (hk : k ≤ 2*r) :
    let j := sourceSite r
    let u := 4*distance r
    let t := 16*k+4
    let edited := edit (run x t) (j+↑t) (!mode c a (k+1))
    let z := atSite (run edited (u-t)) (j+↑u+6)
    Command z (!(a ^^ !c)) ∧ Register z (p ^^ !a) q ∧
      Register (turn z) (p ^^ c) (q ^^ p ^^ a) := by
  intro j u t edited z
  have h₁ := (compute_series h k hk).low
  rw [atSite,Int.add_zero,front] at h₁
  have h₂ := received h
  rw [checkpoint,show -(6:Int)*distance r=sourceSite r+6 by unfold sourceSite;rw [site_eq];omega] at h₂
  have g := intervene (t:=16*k+4) (by rw [distance_eq]; omega) h₂.1 h₂.2
  dsimp only at g
  rw [h₁] at g
  exact ⟨g.1,g.2.1,by cases p <;> cases q <;> cases a <;> cases c <;> exact g.2.2⟩

theorem clock_bound (r n : Nat) (nonempty : 0 < n) :
    4*distance r+4 < period (4*r) n := by
  have big : pitch (4*r) ≤ pitch (4*r)*n := Nat.le_mul_of_pos_right _ nonempty
  have := Nat.lt_two_pow_self (n:=pitch (4*r)*n)
  rw [distance_eq]
  unfold period
  unfold pitch at *
  omega

end Rule30.PhaseReader.Memory
