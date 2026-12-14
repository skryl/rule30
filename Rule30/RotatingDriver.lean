import Rule30.Ruler

/-!
A fixed 19-site background with a 3,705-tick temporal cycle in the
right-moving frame. At every 195 ticks it advances by 15 sites. Put
zeros to its right. No power of two returns this entire row, but every
suffix has a power-of-two period. The first differences are therefore
unboundedly many reusable control cells.
-/
namespace Rule30.Rotor
open Plan.Packed Ruler

def pattern (w : Nat) : Row := fun j => w.testBit (j%19).toNat

def rotate (w : Nat) :=
  let r := (w &&& ones 19) ||| ((w &&& 3) <<< 19)
  (r ^^^ ((r >>> 1) ||| (r >>> 2))) &&& ones 19

def rounds (w : Nat) : Nat → Nat
  | 0 => w
  | t+1 => rounds (rotate w) t

def drive := 500431

def ground := pattern drive

def start : Row := fun i => if i<0 then ground i else false

theorem tick (x : Row) (j : Int) : frame x 1 j =
    (x j ^^ (x (j+1) || x (j+2))) := by
  change localRule (x (j+1-1)) (x (j+1)) (x (j+1+1)) = _
  rw [show j+1+1=j+2 by omega,Int.add_sub_cancel]
  rfl

private theorem ringBit (w k : Nat) (h : k<21) :
    ((w &&& ones 19) ||| ((w &&& 3) <<< 19)).testBit k =
      w.testBit (k%19) := by
  rw [Nat.testBit_or,Nat.testBit_and,ones_bit,Nat.testBit_shiftLeft,Nat.testBit_and,
    show 3=ones 2 by rfl,ones_bit]
  by_cases lo : k<19
  · simp [lo,Nat.mod_eq_of_lt lo,show ¬19≤k by omega]
  simp [lo,show 19≤k by omega,show k-19<2 by omega,show k%19=k-19 by omega]

theorem rotating (w : Nat) : frame (pattern w) 1 = pattern (rotate w) := by
  funext i
  have hi : (i%19).toNat < 19 := by omega
  rw [tick]
  simp only [pattern,rotate]
  rw [Nat.testBit_and,ones_bit,Nat.testBit_xor,ringBit w _ (by omega),Nat.testBit_or,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  rw [ringBit w _ (by omega),ringBit w _ (by omega),
    Nat.mod_eq_of_lt hi,show (1+(i%19).toNat)%19=((i+1)%19).toNat by omega,
    show (2+(i%19).toNat)%19=((i+2)%19).toNat by omega]
  simp [hi]

theorem iterate_ring (w t : Nat) : frame (pattern w) t = pattern (rounds w t) := by
  induction t generalizing w with
  | zero => rw [origin,rounds]
  | succ t ih => rw [rounds,show t+1=1+t by omega,add,rotating,ih]

theorem shift_frame (x : Row) (k : Int) (t : Nat) (i : Int) :
    frame (fun j => x (j+k)) t i = frame x t (i+k) := by
  induction t generalizing i with
  | zero => rw [origin,origin]
  | succ t ih =>
    rw [add,add,tick,tick,ih,ih,ih,show i+1+k=i+k+1 by omega,
      show i+2+k=i+k+2 by omega]

theorem rotate15 (i : Int) : frame ground 195 i = ground (i+15) := by
  unfold ground
  rw [iterate_ring]
  have h : ∀ i : Fin 19,
      (rounds drive 195).testBit i.val = drive.testBit ((i.val+15)%19) := by decide +kernel
  rw [pattern,pattern,h ⟨(i%19).toNat,by omega⟩]
  congr 1;dsimp;omega

theorem shifts (n : Nat) (i : Int) : frame ground (195*n) i = ground (i+15*n) := by
  induction n generalizing i with
  | zero => simp [origin]
  | succ n ih =>
    rw [Nat.mul_succ,add,show frame ground (195*n)=(fun j => ground (j+15*n)) by
      funext j;exact ih j,shift_frame,rotate15]
    congr 1;omega

theorem returns : frame ground 3705 = ground := by
  funext i
  rw [show 3705=195*19 by rfl,shifts,ground,pattern,pattern]
  congr 1;omega

private theorem odd (i : Nat) : 2^i%19 ≠ 0 := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ];omega

private theorem noReturn (i : Nat) : frame ground (2^i) ≠ ground := by
  intro eq
  have mul (n : Nat) : frame ground (n*2^i)=ground := by
    induction n with
    | zero => rw [Nat.zero_mul,origin]
    | succ n ih => rw [Nat.succ_mul,add,ih,eq]
  have a := mul 195
  let k := (15*2^i)%19
  have k0 : k ≠ 0 := by have := odd i;unfold k;omega
  let point (k : Fin 19) : Nat := [0, 3, 2, 1, 0, 0, 2, 1, 0, 1, 0, 0, 0, 1, 0, 4, 4, 4, 4][k.val]!
  have separate : ∀ k : Fin 19, k.val ≠ 0 →
      point k < 19 ∧ drive.testBit ((point k+k.val)%19) ≠ drive.testBit (point k) := by
    unfold point;decide +kernel
  let t : Fin 19 := ⟨k,by unfold k;omega⟩
  obtain ⟨lt,z⟩ := separate t k0
  let j : Fin 19 := ⟨point t,lt⟩
  have e := shifts (2^i) j.val
  rw [a,ground,pattern,pattern] at e
  apply z
  rw [show ((↑j.val:Int)%19).toNat=j.val by omega,
    show ((↑j.val+15*↑(2^i:Nat):Int)%19).toNat=(j.val+k)%19 by unfold k;omega] at e
  exact e.symm

theorem before {j : Int} {t : Nat} (far : j+2*t<0) :
    frame start t j = frame ground t j := by
  exact light_cone (fun k _ hk => if_pos (by omega))

theorem right (t : Nat) (j : Int) (pos : 0≤j) : frame start t j = start j := by
  induction t generalizing j with
  | zero => rw [origin]
  | succ t ih =>
    rw [add,tick,ih _ pos,ih _ (by omega),ih _ (by omega)]
    simp [start,show ¬j+1<0 by omega,show ¬j+2<0 by omega]

def bound (i : Nat) := 2*2^i+18

private theorem witness (i : Nat) :
    ∃ d ≤ bound i, frame start (2^i) (site d) ≠ start (site d) := by
  apply Classical.byContradiction
  intro h
  apply noReturn i
  funext j
  let d := 2*2^i+((-1-j-2*↑(2^i:Nat))%19).toNat
  have f : site d+2*↑(2^i:Nat)<0 := by unfold site d;omega
  have a : frame start (2^i) (site d)=start (site d) :=
    Classical.byContradiction (fun z => h ⟨d,by unfold d bound;omega,z⟩)
  rw [before f,start,if_pos (show site d < 0 by unfold site;omega),ground,iterate_ring,pattern,pattern] at a
  rw [ground,iterate_ring,pattern,pattern,
    show j%19=site d%19 by unfold site d;omega]
  exact a

def changed (i d : Nat) := frame start (2^i) (site d) ^^ start (site d)

def tap (i : Nat) := Odometer.first (changed i) (bound i)

def atSite (i : Nat) := site (tap i)

theorem edge (i : Nat) : Rightmost (frame start (2^i)) start (atSite i) := by
  obtain ⟨_,prior,last⟩ := Odometer.first_spec (changed i) (bound i)
  constructor
  · intro eq
    have z : changed i (tap i)=false := by unfold atSite at eq;simp [changed,eq]
    have b : tap i=bound i := last z
    obtain ⟨d,hd,p⟩ := witness i
    by_cases lt : d<tap i
    · have u := prior d lt
      simp [changed,Odometer.blank,p] at u
    rw [show d=tap i by omega] at p
    exact p eq
  · intro j hj
    by_cases pos : 0≤j
    · exact right _ j pos
    have p := prior (-1-j).toNat (by unfold atSite site tap at hj;omega)
    simpa [changed,Odometer.blank,show site (-1-j).toNat=j by unfold site;omega] using p

theorem shift (i t : Nat) : Rightmost (frame start (2^i+t)) (frame start t) (atSite i) := by
  rw [add];exact front (edge i) _

theorem grows (i : Nat) : tap i < tap (i+1) := by
  have a := edge i
  have b := shift i (2^i)
  have c := edge (i+1)
  rw [Nat.pow_succ,Nat.mul_two] at c
  by_cases lt : tap (i+1)<tap i
  · exact False.elim (c.1 ((b.2 _ (by unfold atSite site;omega)).trans
      (a.2 _ (by unfold atSite site;omega))))
  by_cases eq : tap (i+1)=tap i
  · rw [show atSite (i+1)=atSite i by unfold atSite;rw [eq]] at c
    exact False.elim ((show ∀ r s t : Bool, r ≠ s → s ≠ t → r=t by decide) _ _ _ b.1 a.1 |> c.1)
  omega

theorem depth (i : Nat) : i≤tap i := by
  induction i with
  | zero => omega
  | succ i ih => exact Nat.lt_of_le_of_lt ih (grows i)

theorem intact (i m t : Nat) : ∀ j>atSite i,
    frame start (2^i*m+t) j = frame start t j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (2^i*m),Nat.add_assoc]
    exact fun j hj => ((shift i _).2 j hj).trans (ih j hj)

theorem phase (i m t : Nat) : frame start (2^i*m+t) (atSite i) =
    (frame start t (atSite i) ^^ decide (m%2=1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm (2^i*m),Nat.add_assoc]
    have flip := (shift i (2^i*m+t)).1
    rw [ih] at flip
    rw [show decide ((m+1)%2=1)= !decide (m%2=1) by
      exact Bool.eq_iff_iff.mpr (by simp;omega)]
    exact (show ∀ a b c : Bool, a ≠ (b ^^ c) → a=(b ^^ !c) by decide) _ _ _ flip

end Rule30.Rotor
