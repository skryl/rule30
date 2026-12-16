import Rule30.HiddenTileHollyNinePlan
import Rule30.HiddenTileHollyNineDetector

/-! An arbitrary nine-state transformation, with one compulsory
observation before its action. All 99 subsequent instructions keep
the alarm line quiet, regardless of their intermediate states. -/
namespace Rule30.HiddenTile.Holly.Home.Nine
namespace Program

abbrev Tables := Nat → Mapping
def inverse (i : Phase) : Phase := [6,1,5,0,3,2,4,8,7][i.val]!
def adjust (m : Mapping) := fun i => m (inverse i)
def code (m : Mapping) := 5::plan (adjust m) 9
def feed (p : Tables) : Feed := fun k => opcode (code (p (k/100)))[k%100]!
def value (p : Tables) (i : Phase) : Nat → Phase
  | 0 => i
  | k+1 => p k (value p i k)
def Loaded (x : Row) (p : Tables) (i : Phase) := Aligned x (feed p) 0 i

variable {p : Tables} {i : Phase} {m : Mapping} {k n : Nat} {x : Row}

theorem inverse.left (i : Phase) : inverse (effect (opcode 5) i)=i := by decide +revert +kernel

theorem width (m : Mapping) : (code m).length=100 := by
  rw [code,List.length_cons,(complete (adjust m) 0).1]

theorem result (m : Mapping) (i : Phase) : exec (code m) i=m i := by
  rw [code,exec,(complete _ _).2.2,adjust,inverse.left]

theorem clear (m : Mapping) (l : 0<k) (u : k<100) :
    cost (opcode (code m)[k]!).pre<5 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  let r := plan (adjust m) 9
  have q : j<r.length := by unfold r;rw [(complete _ 0).1];omega
  have h : quiet r=true := (complete _ 0).2.1
  have e := (List.all_eq_true.mp h) r[j] (List.getElem_mem q)
  rw [show 1+j=j+1 by omega,code]
  simpa [r,q] using of_decide_eq_true e

theorem dropFirst (f : Feed) (n : Nat) (i : Phase) (k : Nat) :
    state f n i (k+1)=state f (n+1) (effect (f n) i) k := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    rw [state,ih,state,show n+(k+1)=n+1+k by omega]

theorem process (f : Feed) (w : List Nat) (n : Nat) (i : Phase)
    (h : ∀j,j<w.length → f (n+j)=opcode w[j]!) : state f n i w.length=exec w i := by
  induction w generalizing n i with
  | nil => rfl
  | cons k w ih =>
    have a := h 0 (by simp)
    simp only [Nat.add_zero,List.getElem!_cons_zero] at a
    rw [List.length_cons,dropFirst,a,exec]
    apply ih
    intro j l
    rw [show n+1+j=n+(j+1) by omega,h _ (by simp;omega)]
    simp

theorem block (p : Tables) (n : Nat) (i : Phase) :
    state (feed p) (100*n) i 100=p n i := by
  have h := process (feed p) (code (p n)) (100*n) i (by
    intro j u
    rw [width] at u
    rw [feed,show (100*n+j)/100=n by omega,show (100*n+j)%100=j by omega])
  rwa [width,result] at h

theorem combine (f : Feed) (n : Nat) (i : Phase) (r s : Nat) :
    state f n i (r+s)=state f (n+r) (state f n i r) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [←Nat.add_assoc,state,ih,state,Nat.add_assoc]

theorem computed (p : Tables) (i : Phase) (n : Nat) :
    state (feed p) 0 i (100*n)=value p i n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,combine,Nat.zero_add,ih,block,value]

theorem observedAt (p : Tables) (i : Phase) (k : Nat) :
    active (feed p k) (state (feed p) 0 i k) ↔ ∃n,k=100*n ∧ value p i n=4 := by
  by_cases g : k%100=0
  · let n := k/100
    have e : k=100*n := by unfold n;omega
    rw [e,computed,show feed p (100*n)=opcode 5 by
      rw [feed,show 100*n%100=0 by omega,code];rfl,mark]
    constructor
    · exact fun h => ⟨n,rfl,h⟩
    rintro ⟨r,u,w⟩
    rwa [show n=r by omega]
  constructor
  · intro h
    have u := h.1
    rw [feed] at u
    have a := clear (p (k/100)) (k:=k%100) (by omega) (by omega)
    omega
  rintro ⟨_,l,_⟩
  omega

theorem recurringFeed (l : 0<n) (h : ∀k,p (k+n)=p k) :
    Repeats (feed p) 0 (100*n) := by
  refine ⟨by omega,fun k _ => ?_⟩
  rw [feed,feed,show (k+100*n)/100=k/100+n by omega,h,show (k+100*n)%100=k%100 by omega]

theorem installAll (l : 0<n) (h : ∀k,p (k+n)=p k) :
    ∃e : Encoding,∀i,Loaded (e.row (List.replicate i.val false)) p i := by
  obtain ⟨a,d,q,_,g⟩ := recurring (recurringFeed l h)
  refine ⟨install (feed p) a d q,fun i => ?_⟩
  have z := g (List.replicate i.val false)
  rwa [reads] at z

theorem Loaded.read (g : Loaded x p i) (n : Nat) (j : Phase) :
    shows (run x (1228700*n)) j ↔ j=value p i n := by
  have e := Aligned.stored g (100*n) j
  rwa [computed,show 12287*(100*n)=1228700*n by omega] at e

def signal (p : Tables) (i : Phase) (t : Nat) :=
  ∃n,t=1228700*n+952 ∧ value p i n=4

theorem Loaded.alarm (g : Loaded x p i) (t : Nat) :
    (found x t ↔ signal p i t) ∧ (detector.fires (run x t) ↔ signal p i t) := by
  unfold Loaded at g
  rw [g.decode,g.detect,and_self]
  constructor
  · rintro ⟨k,rfl,a⟩
    obtain ⟨n,rfl,b⟩ := (observedAt _ _ _).mp a
    exact ⟨n,by unfold anchor period;omega,b⟩
  rintro ⟨n,rfl,b⟩
  exact ⟨100*n,by unfold anchor period;omega,(observedAt _ _ _).mpr ⟨n,rfl,b⟩⟩

theorem Loaded.heartbeat (g : Loaded x p i) (n : Nat) :
    run x (1228700*n+1438) sensor=decide (value p i n≠4) := by
  have u : feed p (100*n)=opcode 5 := by
    rw [feed,show 100*n%100=0 by omega,code];rfl
  rw [show 1228700*n+1438=anchor (100*n)+486 by unfold anchor period;omega,
    Aligned.hears g _ _ (by decide),computed,u,heard]
  by_cases e : value p i n=4
  · rw [if_pos ⟨(mark _).mpr e,rfl⟩,e];decide
  rw [if_neg (fun a => e ((mark _).mp a.1)),decide_eq_true e]
  decide

theorem Loaded.trace {v : Row} {j : Phase} (g : Loaded x p i) (h : Loaded v p j)
    (t : Nat) (a : ∀n,t=1228700*n+1438 → (value p i n=4 ↔ value p j n=4)) :
    run x t sensor=run v t sensor := by
  apply Aligned.trace g h
  intro k l
  rw [observedAt,observedAt]
  constructor
  · rintro ⟨n,rfl,b⟩
    exact ⟨n,rfl,(a n (by unfold period at l;omega)).mp b⟩
  rintro ⟨n,rfl,b⟩
  exact ⟨n,rfl,(a n (by unfold period at l;omega)).mpr b⟩

end Program
end Rule30.HiddenTile.Holly.Home.Nine
