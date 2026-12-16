import Rule30.TagRelayApexPeriod

/-! One common repeated command. The first occurrence of the pair 1,0 at a fixed lag identifies the entire four-bit phase. No other tick gives such a pair until the same phase recurs. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

namespace Dial
open Stream (Program state)

def program : Program := fun _ => command 5
def rank (i : Nibble) : Nat :=
  [15,10,2,7,3,0,9,14,13,11,5,6,12,8,4,1][i.val]!
def first (i : Nibble) := 17122*rank i+2115
def hit (x : Row) (t : Nat) := Echo.pair x 17122 t=(true,false)

theorem small (i : Nibble) : rank i<16 := by decide +revert +kernel

theorem rank_eq (i j : Nibble) : rank i=rank j ↔ i=j := by decide +revert +kernel

private theorem zero (i : Nibble) : rank i=0 ↔ i=5 := by decide +revert +kernel

private theorem order (i : Nibble) : (rank (turn 5 i)+1)%16=rank i := by decide +revert +kernel

theorem phase (i : Nibble) (n : Nat) : (rank (state program i n)+n)%16=rank i := by
  induction n with
  | zero => change (rank i+0)%16=rank i;have := small i;omega
  | succ n ih =>
    change (rank (turn 5 (state program i n))+(n+1))%16=rank i
    have := order (state program i n)
    omega

theorem cycle (i : Nibble) (n : Nat) : state program i (n+16)=state program i n := by
  apply (rank_eq _ _).mp
  have := small (state program i n)
  have := small (state program i (n+16))
  have := phase i n
  have := phase i (n+16)
  omega

theorem marked (i : Nibble) (n : Nat) : state program i n=5 ↔ n%16=rank i := by
  rw [←zero]
  have := phase i n
  have := small (state program i n)
  omega

theorem date (n : Nat) : Echo.sample program n=17122*n+2115 := by
  suffices e : Stream.clock program n=17122*n by rw [Echo.sample,e]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Stream.clock,ih,Nat.mul_succ]
    rfl

variable {x v : Row} {i a : Nibble}

theorem detects (g : Ready x (Stream.tape program 0) i) (t : Nat) :
    hit x t ↔ ∃q,t=first i+273952*q := by
  have h : Echo.Repeats program 1 := fun _ => rfl
  have e := h.pair_iff (fun _ => Echo.basic 5) g t true
  change Echo.pair x (Stream.clock program 1) t=(true,!true) ↔ _
  rw [e]
  simp only [date,marked,decide_eq_true_eq,Bool.not_true,decide_eq_false_iff_not]
  unfold first
  constructor
  · rintro ⟨n,rfl,b,_⟩
    exact ⟨n/16,by omega⟩
  rintro ⟨q,rfl⟩
  have := small i
  exact ⟨rank i+16*q,by omega,by omega,by omega⟩

theorem earliest (g : Ready x (Stream.tape program 0) i) :
    hit x (first i) ∧ ∀t<first i,¬hit x t := by
  refine ⟨(detects g _).mpr ⟨0,rfl⟩,?_⟩
  intro t l h
  obtain ⟨q,p⟩ := (detects g t).mp h
  omega

theorem distinguish (i : Nibble) (h : Ready v (Stream.tape program 0) a) :
    hit v (first i) ↔ i=a := by
  rw [detects h]
  constructor
  · rintro ⟨q,p⟩
    have := small i
    have := small a
    apply (rank_eq _ _).mp
    unfold first at p
    omega
  rintro rfl
  exact ⟨0,rfl⟩

theorem periodic (g : Ready x (Stream.tape program 0) i) (t : Nat) :
    run x (273952+t) sensor=run x t sensor := by
  have e : Echo.Repeats program 16 := fun _ => rfl
  have r := e.ready g
  have a : state program i 16=i := cycle i 0
  have w : Stream.clock program 16=273952 := rfl
  rw [a,w] at r
  rw [run_add]
  exact (Echo.quiet (fun _ => Echo.basic 5) r g).mpr (fun _ => Iff.rfl) t

/-- Even after ignoring any finite prefix, every period of the raw
column is a multiple of the sixteen-turn period. -/
theorem least (g : Ready x (Stream.tape program 0) i) (p n : Nat)
    (e : ∀t,n≤t → run x (p+t) sensor=run x t sensor) :
    273952 ∣ p := by
  let t := first i+273952*n
  have q : n≤t := by unfold t;omega
  have m : hit x t := (detects g t).mpr ⟨n,rfl⟩
  have r : hit x (p+t) := by
    rw [hit,Echo.pair,e t q,show 17122+(p+t)=p+(17122+t) by omega,e _ (by omega)]
    exact m
  obtain ⟨j,a⟩ := (detects g _).mp r
  exact ⟨j-n,by unfold t at a;omega⟩

theorem onExteriors (choose : List Bool → Nibble) :
    ∃e : Encoding,∀w,Ready (e.row w) (Stream.tape program 0) (choose w) ∧
      (∀t,hit (e.row w) t ↔ ∃q,t=first (choose w)+273952*q) ∧
      (∀t,run (e.row w) (273952+t) sensor=run (e.row w) t sensor) := by
  have h : Echo.Repeats program 1 := fun _ => rfl
  obtain ⟨e,r⟩ := h.encoding (by decide) choose
  exact ⟨e,fun w => ⟨r w,detects (r w),periodic (r w)⟩⟩

end Dial


end Rule30.TagRelay.Apex
