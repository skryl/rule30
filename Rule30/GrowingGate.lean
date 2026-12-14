import Rule30.ZeroReturn

/-!
A nonlinear branch on an eight-cell periodic background. One value
returns to a zero separator after seven columns. The other skips it,
returns after 74, and begins an unbounded sequence of doublings.
-/
namespace Rule30.ZeroReturn
open Carrier

def lane (p a : Nat) : Word p where
  bit t := a.testBit (t%p)
  period t := by simp

variable {p d code : Nat}

def row (p code i : Nat) := lane p (code >>> (p*i))

def Valid (p code d : Nat) :=
  ∀ j : Fin d,
    (¬ ∀ i : Fin p, (row p code (j.val+1)).bit i.val = false) ∧
    ∀ i : Fin p, (row p code (j.val+2)).bit (i.val+1) =
      localRule ((row p code j.val).bit i.val) ((row p code (j.val+1)).bit i.val)
        ((row p code (j.val+2)).bit i.val)

instance (p c d : Nat) : Decidable (Valid p c d) := by unfold Valid; infer_instance

theorem Valid.test (h : Valid p code d) (hp : 0 < p) {j : Nat} (hj : j < d) :
    (row p code (j+1) ≠ nil p) ∧
    Recurs (row p code j) (row p code (j+1)) (row p code (j+2)).bit := by
  obtain ⟨on,next⟩ := h ⟨j,hj⟩
  constructor
  · intro eq
    apply on
    intro i
    change (row p code (j+1)).bit i.val = false
    rw [eq]
    rfl
  · intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases lt : t < p
      · exact next ⟨t,lt⟩
      rw [show t=t-p+p by omega, show t-p+p+1=t-p+1+p by omega,
          Word.period,Word.period,Word.period,Word.period]
      exact ih (t-p) (by omega)

theorem certify (hp : 0 < p) {u v : Word p}
    (a : row p code 0 = nil p) (b : row p code 1 = u) (h : Valid p code d)
    (last : row p code d = v) (stop : row p code (d+1) = nil p) :
    distance hp u = d ∧ scatter hp u = v := by
  have tr (k : Nat) (hk : k ≤ d) :
      track hp u k = (row p code k,row p code (k+1)) := by
    induction k with
    | zero => rw [a,b];rfl
    | succ k ih =>
      obtain ⟨nz,step⟩ := h.test hp (j:=k) (by omega)
      rw [show track hp u (k+1) = go hp (track hp u k) by rfl,ih (by omega)]
      change go hp (row p code k,row p code (k+1)) =
        (row p code (k+1),row p code (k+2))
      simp only [go,dif_neg nz,solve_unique hp nz step]
  have endAt := tr d (by omega)
  rw [last,stop] at endAt
  have length : distance hp u = d := by
    by_cases early : distance hp u < d
    · have bad := (result hp u).stop
      rw [tr _ (by omega)] at bad
      exact False.elim ((h.test hp early).1 bad)
    by_cases late : d < distance hp u
    · exact False.elim ((result hp u).safe _ late (congrArg Prod.snd endAt))
    omega
  exact ⟨length,by rw [scatter,length,endAt]⟩

theorem lane_eq (hp : 0 < p) {a b : Nat}
    (h : ∀ i : Fin p, (lane p a).bit i.val = (lane p b).bit i.val) :
    lane p a = lane p b := Word.small hp (fun t ht => h ⟨t,ht⟩)

theorem lane_nil (hp : 0 < p) {a : Nat}
    (h : ∀ i : Fin p, (lane p a).bit i.val = false) :
    lane p a = nil p := Word.small hp (fun t ht => h ⟨t,ht⟩)

namespace GrowingGate

def sameCode := 0xa53d48fce0
def jumpCode :=
  0x4310a72d0ed66d7641d2ecaae8b22f9b05cdc64b33b38a97e9065b178f8a02deac3e7c110e525cbc5855f54177f00
def evenCode := 0x23c8f322882b3e8cea0e88f28ae8aef8f3882826cafbc8a8e0fff0f800
def oddCode := 0x391e4459046751f547d05e411517dd5fc11d01d91e595d051f3fff0400

theorem stable :
    distance (p:=5) (by decide) (lane 5 7) = 7 ∧
    scatter (by decide) (lane 5 7) = lane 5 20 := by
  apply certify (code:=sameCode)
  all_goals first | apply lane_eq (by decide) | apply lane_nil (by decide) | skip
  all_goals decide +kernel

set_option maxHeartbeats 2000000 in
theorem jump :
    distance (p:=5) (by decide) (lane 5 24) = 74 ∧
    scatter (by decide) (lane 5 24) = lane 5 1 := by
  apply certify (code:=jumpCode)
  all_goals first | apply lane_eq (by decide) | apply lane_nil (by decide) | skip
  all_goals decide +kernel

set_option maxHeartbeats 2000000 in
theorem even :
    distance (p:=10) (by decide) (lane 10 62) = 22 ∧
    scatter (by decide) (lane 10 62) = lane 10 572 := by
  apply certify (code:=evenCode)
  all_goals first | apply lane_eq (by decide) | apply lane_nil (by decide) | skip
  all_goals decide +kernel

set_option maxHeartbeats 2000000 in
theorem odd :
    distance (p:=10) (by decide) (lane 10 961) = 22 ∧
    scatter (by decide) (lane 10 961) = lane 10 913 := by
  apply certify (code:=oddCode)
  all_goals first | apply lane_eq (by decide) | apply lane_nil (by decide) | skip
  all_goals decide +kernel


/-- A background of spatial period eight, written 11100000. -/
def ether (i : Int) := (7:Nat).testBit (i%8).toNat

def patch (a b : Bool) : Row := fun i =>
  if i = 3 then a else if i = 5 then b else ether i

def Input (x : Row) (a b : Bool) := Agree 8 x (patch a b)

theorem spatial (t : Nat) {i j : Int} (e : i%8 = j%8) :
    ray ether t i = ray ether t j := by
  induction t generalizing i j with
  | zero => simp [ray,run,ether,e]
  | succ t ih =>
    rw [advance,advance]
    congr 1 <;> apply ih <;> omega

theorem period : ray ether 5 = ether := by
  have table : ∀ i : Fin 8, ray ether 5 i.val = ether i.val := by decide +kernel
  funext j
  let i : Fin 8 := ⟨(j%8).toNat,by omega⟩
  have e : j%8=(i.val:Int)%8 := by dsimp [i];omega
  rw [spatial 5 e,table]
  unfold ether
  rw [e]

theorem etherReturns (t : Nat) : ray ether (t+5) = ray ether t := by
  rw [Nat.add_comm,Carrier.add,period]

theorem inputReturns (a b : Bool) : Clock.Returns (patch a b) 8 10 5 := by
  have left : Agree 0 (patch a b) ether := by
    intro i hi
    simp [patch,show i ≠ 3 by omega,show i ≠ 5 by omega]
  have table : ∀ u v : Bool, ∀ j : Fin 8,
      sample (patch u v) 15 (j.val+1) = sample (patch u v) 10 (j.val+1) := by
    decide +kernel
  intro i hi
  by_cases low : i ≤ 0
  · rw [left.after _ _ low,left.after _ _ low,etherReturns]
  have e := table a b ⟨(i-1).toNat,by omega⟩
  change sample (patch a b) 15 (↑(i-1).toNat+1) =
    sample (patch a b) 10 (↑(i-1).toNat+1) at e
  rw [show (↑(i-1).toNat:Int)+1=i by omega,sample_eq,sample_eq] at e
  exact e

variable {x : Row} {a b : Bool}

def resultWord (a b : Bool) := if a || !b then lane 5 7 else lane 5 24

/-- The two variable input sites are 3 and 5. The prefix ends at 8.
All later sites may be arbitrary, including the entire right background. -/
theorem trigger (h : Input x a b) : At x 8 10 (nil 5,resultWord a b) := by
  have table : ∀ u v : Bool, ∀ j : Fin 5,
      sample (patch u v) (10+j.val) 7 = false ∧
      sample (patch u v) (10+j.val) 8 = (resultWord u v).bit (10+j.val) := by
    decide +kernel
  have out (t : Nat) (ht : 10 ≤ t) :
      ray (patch a b) t 7 = false ∧ ray (patch a b) t 8 = (resultWord a b).bit t := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases early : t < 15
      · have e := table a b ⟨t-10,by omega⟩
        simp only [Nat.add_sub_of_le ht,sample_eq] at e
        exact e
      have advance := (inputReturns a b).later (t:=t-5) (by omega)
      rw [show t=t-5+5 by omega,advance 7 (by decide),advance 8 (by decide),Word.period]
      exact ih (t-5) (by omega) (by omega)
  exact ⟨fun t ht => (Agree.after h t 7 (by decide)).trans (out t ht).1,
    fun t ht => (Agree.after h t 8 (by decide)).trans (out t ht).2⟩

/-- If the output is 0, its settled column is the complement of the
background. Every positive multiple of the spatial period witnesses this. -/
theorem disturbed (h : Input x false true) : Defect x 8 8 := by
  have left : Agree 0 x ether := by
    intro i hi
    rw [h i (by omega)]
    simp [patch,show i ≠ 3 by omega,show i ≠ 5 by omega]
  have returns (k : Nat) : ray ether (5*k) = ether := by
    induction k with
    | zero => funext j; simp [ray,run]
    | succ k ih => rw [Nat.mul_succ,etherReturns,ih]
  intro k pos s
  let t := 5*(s+2)
  have phase := (trigger h).2 t (by dsimp [t];omega)
  change ray x t 8 = (24:Nat).testBit (t%5) at phase
  have low : 8-↑(k*8) ≤ (0:Int) := by omega
  refine ⟨t,by dsimp [t];omega,?_⟩
  rw [phase,left.after _ _ low,returns,show t%5=0 by dsimp [t];omega,
    ether,show (8-↑(k*8))%8=(0:Int) by omega]
  decide

def launch : State := ⟨8,10,5,by decide,lane 5 24⟩

/-- The nonlinear branch selects a path with unbounded word growth. -/
theorem growing (h : Input x false true) (k : Nat) :
    ∃ n ≥ k, parity (launch.rounds x n).output = true ∧
      (launch.rounds x (n+1)).width = 2 * (launch.rounds x n).width :=
  State.Ready.doubles (u:=launch) (trigger h) (disturbed h) k


/-- Advance one extra site whenever the last known bit is high. -/
def frontier (y : Row) : Nat → Int
  | 0 => 8
  | t+1 => let j := frontier y t
           if sample y t j then j+1 else j

theorem expand {y : Row} (h : Agree 8 x y) (t : Nat) :
    Agree (frontier y t) (ray x t) (ray y t) := by
  induction t with
  | zero => exact h.after 0
  | succ t ih =>
    intro i hi
    rw [frontier,sample_eq] at hi
    by_cases low : i ≤ frontier y t
    · rw [advance,advance,ih _ (by omega),ih _ (by omega),ih _ low]
    split at hi
    · rename_i high
      have e : i-1=frontier y t := by omega
      rw [advance,advance,ih _ (by omega),ih _ (by omega),e,high]
      simp [localRule]
    omega

/-- A high value at site 3 bypasses the first latch and *forces* the
second latch. The result is independent of every cell to the right of the patch. -/
theorem bypass (h : Input x true b) :
    Agree 15 (ray x 20) ether ∧ ray x 20 16 = false := by
  have reach : ∀ v : Bool, 16 ≤ frontier (patch true v) 20 := by decide +kernel
  have table : ∀ v : Bool, ∀ j : Fin 16,
      sample (patch true v) 20 j.val = ether j.val := by decide +kernel
  have fire : ∀ v : Bool, sample (patch true v) 20 16 = false := by decide +kernel
  have inRange := expand h 20
  constructor
  · intro i hi
    rw [inRange _ (Int.le_trans (by omega : i ≤ 16) (reach b))]
    by_cases neg : i < 0
    · have left : Agree 0 (patch true b) ether := by
        intro j hj
        simp [patch,show j ≠ 3 by omega,show j ≠ 5 by omega]
      have e : ray ether 20 = ether := by
        rw [show 20 = 15+5 by rfl,etherReturns,show 15=10+5 by rfl,etherReturns,
          show 10=5+5 by rfl,etherReturns,period]
      rw [left.after _ _ (by omega),e]
    have e := table b ⟨i.toNat,by omega⟩
    change sample (patch true b) 20 i.toNat = ether i.toNat at e
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ i),sample_eq] at e
  rw [inRange _ (reach b),← sample_eq,fire]

theorem delayed (h : Input x true b) :
    At x 16 20 (nil 5,lane 5 24) ∧ Defect x 16 8 := by
  obtain ⟨prefix',flipped⟩ := bypass h
  have same (t : Nat) (ht : 20 ≤ t) : Agree 15 (ray x t) (ray ether t) := by
    have base : ray ether 20 = ether := by
      rw [show 20=15+5 by rfl,etherReturns,show 15=10+5 by rfl,etherReturns,
        show 10=5+5 by rfl,etherReturns,period]
    have e := prefix'.after (t-20)
    rw [← Carrier.add,Nat.add_sub_of_le ht] at e
    rw [show ray ether (t-20) = ray ether t by
      calc
        _ = ray (ray ether 20) (t-20) := by rw [base]
        _ = _ := by rw [← Carrier.add,Nat.add_sub_of_le ht]] at e
    exact e
  have bits (t : Nat) :
      ray ether t 15 = false ∧ (!ray ether t 16) = (lane 5 24).bit t := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases lt : t < 5
      · exact (show ∀ j : Fin 5, ray ether j.val 15 = false ∧
          (!ray ether j.val 16) = (lane 5 24).bit j.val by decide +kernel) ⟨t,lt⟩
      rw [show t=t-5+5 by omega,etherReturns,Word.period]
      exact ih (t-5) (by omega)
  have invert (t : Nat) (ht : 20 ≤ t) : ray x t 16 = !ray ether t 16 := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases base : t+1=20
      · rw [base,flipped,(bits 20).2];decide
      have le : 20 ≤ t := by omega
      rw [advance,advance,same t le _ (by decide),same t le _ (by decide),ih le,
        show (16:Int)-1=15 by rfl,(bits t).1]
      simp [localRule]
  constructor
  · exact ⟨fun t ht => (same t ht 15 (by decide)).trans (bits t).1,
      fun t ht => (invert t ht).trans (bits t).2⟩
  intro k pos s
  refine ⟨s+20,by omega,?_⟩
  rw [invert _ (by omega),same _ (by omega) _ (by omega),
    spatial (s+20) (i:=16-↑(k*8)) (j:=16) (by omega)]
  simp

def secondLaunch : State := ⟨16,20,5,by decide,lane 5 24⟩

theorem also_growing (h : Input x true b) (k : Nat) :
    ∃ n ≥ k, parity (secondLaunch.rounds x n).output = true ∧
      (secondLaunch.rounds x (n+1)).width = 2 * (secondLaunch.rounds x n).width :=
  State.Ready.doubles (u:=secondLaunch) (delayed h).1 (delayed h).2 k


/-- No assumption about the post-branch initialization is needed. -/
theorem quiet (h : Input x a b) (guard : (a || !b) = true) :
    Phase x 15 45 (nil 5) ∧ ∀ t ≥ 45, ray x (t+5) 16 = ray x t 16 := by
  have ready := trigger h
  rw [resultWord,if_pos guard] at ready
  have e := event (by decide) _ ready
  dsimp only at e
  rw [stable.1,stable.2] at e
  refine ⟨e.2.1.2,?_⟩
  intro t ht
  exact (e.2.2.2 t ht).trans (by rw [show parity (lane 5 20)=false by decide,Bool.xor_false,show (8:Int)+↑(7:Nat)+1=16 by omega])

theorem firstPair {j : Int} {s : Nat} (h : At x j s (nil 5,lane 5 24)) :
    At x (j+74) (s+370) (lane 5 1,nil 5) ∧
    (∀ t ≥ s+370, ray x (t+5) (j+75) = !ray x t (j+75)) ∧
    (At x (j+75) (s+370) (nil 10,lane 10 62) ∨
     At x (j+75) (s+370) (nil 10,lane 10 961)) := by
  have e := event (by decide) _ h
  dsimp only at e
  rw [jump.1,jump.2] at e
  have site : j+75 = j+74+1 := by omega
  rw [site]
  refine ⟨e.2.1,?_,?_⟩
  · intro t ht
    exact (e.2.2.2 t ht).trans (by rw [show parity (lane 5 1)=true by decide];simp)
  let k := s+370
  let bit := integral (lane 5 1) k ^^ ray x k (j+74+1)
  have actual : Phase x (j+74+1) k (integrate (lane 5 1) bit) :=
    e.2.1.1.sum e.2.1.2
  have zero : Phase x (j+74+1-1) k (nil 10) := by
    rw [Int.add_sub_cancel]
    exact fun t ht => e.2.1.2 t ht
  have choose : ∀ v : Bool, integrate (lane 5 1) v =
      (if v then lane 10 961 else lane 10 62) := by
    intro v
    apply Word.small (by decide)
    intro t ht
    exact (show ∀ u : Bool, ∀ t : Fin 10, (integrate (lane 5 1) u).bit t.val =
      (if u then lane 10 961 else lane 10 62).bit t.val by decide +kernel) v
      ⟨t,ht⟩
  rw [choose] at actual
  split at actual
  · exact Or.inr ⟨zero,actual⟩
  exact Or.inl ⟨zero,actual⟩

theorem secondPair {j : Int} {s : Nat} (h : At x j s (nil 5,lane 5 24)) :
    Phase x (j+97) (s+590) (nil 10) ∧
    ∀ t ≥ s+590, ray x (t+10) (j+98) = !ray x t (j+98) := by
  have eq : j+98 = j+75+22+1 := by omega
  rw [eq,show j+97=j+75+22 by omega,show s+590=s+370+22*10 by omega]
  rcases (firstPair h).2.2 with left|right
  · have e := event (by decide) _ left
    dsimp only at e
    rw [even.1,even.2] at e
    exact ⟨e.2.1.2,fun t ht =>
      (e.2.2.2 t ht).trans (by rw [show parity (lane 10 572)=true by decide];simp)⟩
  · have e := event (by decide) _ right
    dsimp only at e
    rw [odd.1,odd.2] at e
    exact ⟨e.2.1.2,fun t ht =>
      (e.2.2.2 t ht).trans (by rw [show parity (lane 10 913)=true by decide];simp)⟩

theorem fast (h : Input x false true) :
    (∀ t ≥ 380, ray x (t+5) 83 = !ray x t 83) ∧
    (∀ t ≥ 600, ray x (t+10) 106 = !ray x t 106) :=
  ⟨(firstPair (j:=8) (s:=10) (trigger h)).2.1,(secondPair (j:=8) (s:=10) (trigger h)).2⟩

theorem slow (h : Input x true b) :
    (∀ t ≥ 390, ray x (t+5) 91 = !ray x t 91) ∧
    (∀ t ≥ 610, ray x (t+10) 114 = !ray x t 114) :=
  ⟨(firstPair (delayed h).1).2.1,(secondPair (delayed h).1).2⟩

end GrowingGate
end Rule30.ZeroReturn
