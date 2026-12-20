import Rule30.Carrier

/-!
A fixed two-cell alarm beside a period-seven background. The four
phases of site zero are 1110. At tick 8 a single generated gate
can interrupt the second cycle. The infinite case uses a closed
set of 149 prefixes, with no restriction beyond the first 13 bits.
-/
namespace Rule30.TrackBeaconGrowth
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2500000

def band (t : Nat) : Nat :=
  match t%4 with
  | 0 => 125
  | 1 => 1
  | 2 => 67
  | _ => 38

def west (t j : Nat) := (band t).testBit (j%7)
def alarm : Detector := ⟨-1,[false,false],by decide⟩

theorem report (x : Row) : alarm.fires x ↔ x (-1)=false ∧ x 0=false := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩, h ⟨1,by decide⟩⟩
  rintro h ⟨i,l⟩
  change i<2 at l
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · exact h.1
  exact h.2

/-- The two variable sites are 4 and 6. All higher sites are blank. -/
def patch (a b : Bool) := 1797+8*a.toNat+32*b.toNat
def seed (a b : Bool) (i : Int) :=
  if i≤0 then west 0 (-i).toNat else (patch a b).testBit (i-1).toNat

def code : Encoding where
  left := ⟨[true,false,true,true,true,true,true],by decide⟩
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := List.ofFn fun i : Fin 13 =>
    (patch (w[0]?.getD false) (w[1]?.getD false)).testBit i.val

theorem install (a b : Bool) : code.row [a,b]=seed a b := by
  funext i
  by_cases e : i≤0
  · simp only [Encoding.row,code,if_pos (show i<1 by omega),seed,if_pos e,
      show (1:Int)-i-1= -i by omega]
    suffices ∀ n : Nat, Period.read ⟨[true,false,true,true,true,true,true],by decide⟩ n=west 0 n
      from this _
    intro n
    rw [Period.read,west]
    exact (show ∀ j : Fin 7,[true,false,true,true,true,true,true].get j=(band 0).testBit j.val
      by decide +kernel) ⟨n%7,by omega⟩
  simp only [Encoding.row,code,if_neg (show ¬i<1 by omega),seed,if_neg e]
  split
  · rw [List.get_eq_getElem,List.getElem_ofFn]; rfl
  next h =>
    rw [List.length_ofFn] at h
    have r : patch a b<2^13 := by cases a <;> cases b <;> decide
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le r (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp [Period.read]

def states (t : Nat) : List Nat :=
  match t%4 with
  | 0 => [171,190,446,702,939,1376,1726,1787,1837,1963,
    2750,2987,3518,3774,3835,4030,4267,4286,4542,4798,
    5035,5472,5822,5883,6059,6078,6315,6590,6846,7083,
    7520,7614,7870,7931,8107,8126]
  | 1 => [130,168,386,424,520,642,1154,1192,1329,1666,
    2216,2532,2568,2690,3377,3496,3714,4226,4264,4482,
    4520,4616,4738,5250,5288,5425,5762,6312,6530,6568,
    6628,6664,6786,7336,7473,7810]
  | 2 => [429,454,685,710,1197,1498,1734,1821,1965,2758,
    2845,3501,3546,3647,3757,3782,4013,4038,4525,4550,
    4781,4806,5293,5594,5830,5917,6061,6086,6573,6598,
    6829,6854,6941,7597,7642,7743,7878,7965,8109,8134]
  | _ => [106,164,420,618,676,832,1098,1188,1642,1700,
    2212,2468,2666,2724,3146,3690,3748,4004,4202,4260,
    4516,4714,4772,4928,5194,5284,5738,5796,6052,6308,
    6564,6762,6820,7242,7786,7844,8100]

def ray (t q : Nat) (e : Bool) (i : Nat) :=
  if i=0 then west t 0 else if i=14 then e else q.testBit (i-1)

def advance (t q : Nat) (e : Bool) : Nat :=
  pack (fun j => localRule (ray t q e j) (ray t q e (j+1)) (ray t q e (j+2))) 13

def Ready (x : Row) (t : Nat) : Prop :=
  (∀ n : Nat,x (-↑n)=west t n) ∧
  ∃ q ∈ states t, ∀ j : Nat,j<13 → x (1+↑j)=q.testBit j

private theorem fence : ∀ t : Fin 4, ∀ n : Fin 7,
    localRule (west t.val (n.val+2)) (west t.val (n.val+1)) (west t.val n.val)
      =west (t.val+1) (n.val+1) := by decide +kernel

private theorem closed : ∀ t : Fin 4, ∀ q ∈ states t.val,
    localRule (west t.val 1) (west t.val 0) (q.testBit 0)=west (t.val+1) 0 ∧
    ∀ e : Bool,advance t.val q e ∈ states (t.val+1) := by decide +kernel

theorem Ready.next {x : Row} {t : Nat} (v : Ready x t) : Ready (step x) (t+1) := by
  obtain ⟨h,q,b,u⟩ := v
  let k : Fin 4 := ⟨t%4,by omega⟩
  have c := closed k q (by simpa [k,states] using b)
  have eq (n : Nat) : west k.val n=west t n := by simp [west,band,k]
  have eq' (n : Nat) : west (k.val+1) n=west (t+1) n := by
    simp only [west,band,show (k.val+1)%4=(t+1)%4 by unfold k;dsimp;omega]
  constructor
  · intro n
    cases n with
    | zero =>
      have e := c.1
      rw [eq,eq,eq'] at e
      change localRule (x (-↑(1:Nat))) (x (-↑(0:Nat))) (x (1+↑(0:Nat)))=_
      rw [h,h,u _ (by decide),e]
    | succ n =>
      rw [step,show -↑(n+1:Nat)-1=(-↑(n+2:Nat):Int) by omega,
        show -↑(n+1:Nat)+1=(-↑n:Int) by omega,h,h,h]
      have a := fence k ⟨n%7,by omega⟩
      rw [eq,eq,eq,eq'] at a
      simpa only [west,Nat.mod_mod,show (n%7+1)%7=(n+1)%7 by omega,
        show (n%7+2)%7=(n+2)%7 by omega] using a
  refine ⟨advance k.val q (x 14),?_,?_⟩
  · simpa only [states,show (k.val+1)%4=(t+1)%4 by unfold k;dsimp;omega] using c.2 (x 14)
  have r (i : Nat) (l : i≤14) : ray k.val q (x 14) i=x i := by
    rw [ray]
    split
    · subst i;rw [eq,←h];rfl
    split
    · subst i;rfl
    rw [← u _ (by omega),show 1+↑(i-1:Nat)=(i:Int) by omega]
  intro j l
  rw [advance,pack_bit,decide_eq_true l,Bool.true_and,r _ (by omega),r _ (by omega),r _ (by omega)]
  unfold step
  congr 2 <;> omega

theorem perpetual (t : Nat) : Ready (run (seed true true) t) t := by
  induction t with
  | zero =>
    refine ⟨?_,1837,by decide,?_⟩
    · intro n
      simp [run,seed]
    intro j l
    rw [run,seed,if_neg (by omega),show (1+↑j-1:Int).toNat=j by omega]
    rfl
  | succ t ih => exact ih.next

theorem silent (t : Nat) : ¬alarm.fires (run (seed true true) t) := by
  have h := (perpetual t).1
  have a : ∀ k : Fin 4, ¬(west k.val 1=false ∧ west k.val 0=false) := by decide
  rw [report]
  change ¬(run (seed true true) t (-↑(1:Nat))=false ∧ run (seed true true) t (-↑(0:Nat))=false)
  rw [h,h]
  simpa [west,band] using a ⟨t%4,by omega⟩

theorem beat (t : Nat) :
    run (seed true true) t 0 = decide (t%4≠3) := by
  have e : ∀ k : Fin 4,west k.val 0=decide (k.val≠3) := by decide
  exact ((perpetual t).1 0).trans (by simpa [west,band] using e ⟨t%4,by omega⟩)

def edited (x : Row) (i : Int) := if i=4 then !(x i) else x i

theorem andCell (a b : Bool) : run (seed a b) 2 4=(a && b) := by
  cases a <;> cases b <;> decide +kernel

theorem gate (a b : Bool) (i : Int) (l : i= -1 ∨ i=0) (t : Nat) (h : t<9) :
    run (seed a b) t i=if t=8 ∧ i=0 then (a && b) else west t (-i).toNat := by
  have f : ∀ a b : Bool, ∀ j : Fin 2, ∀ u : Fin 9,
      Carrier.sample (seed a b) u.val (-↑j.val+↑u.val)=
        if u.val=8 ∧ j.val=0 then (a && b) else west u.val j.val := by decide +kernel
  have z := f a b ⟨(-i).toNat,by omega⟩ ⟨t,h⟩
  rw [Carrier.sample_eq,Carrier.ray] at z
  simpa only [show -↑(-i).toNat+↑t-↑t=i by omega,show (-i).toNat=0 ↔ i=0 by omega] using z

theorem start (a b : Bool) (t : Nat) (h : t<9) :
    alarm.fires (run (seed a b) t) ↔ t=8 ∧ (a && b)=false := by
  rw [report,gate a b _ (Or.inl rfl) t h,gate a b _ (Or.inr rfl) t h]
  generalize (a && b)=c
  exact (show ∀ c : Bool, ∀ s : Fin 9,
    ((if s.val=8 ∧ (-1:Int)=0 then c else west s.val 1)=false ∧
     (if s.val=8 ∧ (0:Int)=0 then c else west s.val 0)=false) ↔
     s.val=8 ∧ c=false by decide +kernel) c ⟨t,h⟩

theorem eventually (a b : Bool) :
    alarm.eventually (seed a b) ↔ (a && b)=false := by
  constructor
  · rintro ⟨t,h⟩
    cases a <;> cases b <;> first | rfl | exact (silent t h).elim
  exact fun h => ⟨8,(start a b 8 (by decide)).mpr ⟨rfl,h⟩⟩

theorem cut : alarm.fires (run (edited (run (seed true true) 2)) 6) := by
  rw [report]
  decide +kernel

end Rule30.TrackBeaconGrowth
