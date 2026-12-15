import Rule30.DoubleTapeThreeTandemTransfer

/-!
One bit, edited after the first X debit has written a zero, changes
the number of Y debits on the same tape. This works at any digit of
either X write of the amount one, independent of the limb boundaries.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Test
open Two.Feedback
open Five.PairLatch (value exact_borrow)
set_option Elab.async false

variable {a : Test} {i j k : Nat} {x : Row} {u v : List Bool} {d : Bool} {b : Bool}

private theorem inactive (w : Bank) (i : Nat) : (w.script (i+1)).next 2=2 := by
  rw [Bank.script,loop_next,next,left,right,exact_borrow,exact_borrow]
  rfl

private theorem drain (h : Ready a.script a.count (i+1) x 2)
    (le : i+1+k≤a.x.count) :
    Ready a.script a.count (i+1+k) (run x (14646*k)) 2 ∧ Clear x (14646*k) := by
  induction k with
  | zero => exact ⟨h,fun _ t => by omega⟩
  | succ k ih =>
    obtain ⟨p,r⟩ := ih (by omega)
    obtain ⟨_,s,t⟩ := p.step (by unfold count split;omega) a.fits
    have q := a.first (i+1+k) (by omega)
    rw [Nat.zero_add,show i+1+k=i+k+1 by omega] at q
    rw [Report.period,show i+1+k=i+k+1 by omega,q,a.x.bank.cost,
      show Report.wait 6+5758=14646 by rfl] at s t
    rw [inactive] at s
    rw [Nat.mul_succ,run_add,show i+1+(k+1)=i+k+1+1 by omega]
    exact ⟨s,r.append t⟩

private theorem cut (one : a.x.amount=1) (lt : i<a.x.count)
    (e : a.x.bank.bits i=u++(d::v)) (first : Bool) :
    let x := a.input 2
    let j := u.length
    run (Bank.row x i) (tick j+3) (origin j+2)=false ∧
    run (Bank.row x i) (tick j+4) (origin j+3)=true ∧
    run (Bank.changed x i j first) first.toNat (origin j+3)=false ∧
    Ready a.script a.count (i+1)
      (run (Bank.changed x i j first) (5758-Tandem.date j first)) 2 := by
  have c : a.x.bank.C 2 (a.x.more+1)=true := by
    rw [(a.x.bank.flags _ _).2,show value (a.x.bank.lower (a.x.more+1))=1 from one]
    rfl
  have g := Bank.enabled c (show i≤a.x.more from Nat.le_of_lt_succ lt)
  have z := (a.first.walk (a.start 2) (by unfold count split;omega) a.fits (Nat.le_of_lt lt)).1
  rw [Nat.zero_add] at z
  obtain ⟨p,k⟩ := Report.End.Tail.payload z (by unfold count split;omega)
  have f := a.first i lt
  rw [Nat.zero_add] at f
  rw [f] at p
  have m := (a.x.bank.block i).single p k (u:=u) (d:=d) (v:=v) e g.1 g.2 first
  dsimp only at m
  rw [edited,show (a.x.bank.block i).op.period=5758 from a.x.bank.cost _] at m
  dsimp only
  rw [Bank.changed,Bank.row,Rule30.run_add (a.input 2) (14646*i) 8888]
  rw [show Report.wait 6=8888 by rfl] at m
  exact m

theorem reroute (one : a.x.amount=1) (lt : i<a.x.count)
    (e : a.x.bank.bits i=u++(d::v)) (first : Bool) :
    let x := a.input 2
    let j := u.length
    let alt := Bank.challenge x i j first
    run (Bank.row x i) (tick j+3) (origin j+2)=false ∧
    run (Bank.row x i) (tick j+4) (origin j+3)=true ∧
    run (Bank.changed x i j first) first.toNat (origin j+3)=false ∧
    Ready a.script a.count a.x.count (alt a.x.time) 2 ∧
    a.y.Trace (alt a.x.time) 2 ∧
    ∀ t, Bank.alarm.fires (alt t) ↔ t=a.date ∧ 2≤a.y.amount := by
  obtain ⟨f,g,h,z⟩ := cut one lt e first
  have b := (a.x.bank.width i).2
  rw [e,List.length_append,List.length_cons] at b
  let x := a.input 2
  let j := u.length
  let T := Bank.instant i j first
  let G := 5758-Tandem.date j first
  let D := 14646*(a.x.count-(i+1))
  have near : T+G+D=a.x.time := by
    have w : (if first then 3 else 4)≤4 := by cases first <;> decide
    unfold T G D Bank.instant Tandem.date tick j Section.time
    omega
  have before : T≤a.x.time := by omega
  obtain ⟨s,r⟩ := drain z (k:=a.x.count-(i+1)) (by omega)
  rw [show i+1+(a.x.count-(i+1))=a.x.count by omega,←Rule30.run_add] at s
  have p : Ready a.script a.count a.x.count (Bank.challenge x i j first a.x.time) 2 := by
    rw [Bank.challenge,if_neg (Nat.not_lt_of_ge before),
      show a.x.time-Bank.instant i j first=G+D by change a.x.time-T=_;omega]
    exact s
  obtain ⟨v,out⟩ := a.lower p
  refine ⟨f,g,h,p,v,?_⟩
  intro t
  change Bank.alarm.fires (Bank.challenge x i j first t) ↔ _
  have late : a.x.time<a.date := by unfold date;omega
  by_cases low : t<T
  · rw [Bank.challenge,if_pos low,show x=a.input 2 from rfl,a.exact_time]
    omega
  by_cases mid : t<a.x.time
  · rw [Bank.challenge,if_neg low]
    refine iff_of_false ?_ (fun w => by omega)
    by_cases early : t-T<G
    · have none := Report.End.Tail.approach (j:=t-T) (x:=Bank.changed x i j first)
        (t:=G) (m:=6) z (by unfold count split;omega) (by unfold G;omega) early
      exact none
    have w := r (t-T-G) (by change t-T-G<D;omega)
    rw [←Rule30.run_add,show (5758-Tandem.date u.length first)+(t-T-G)=t-T by
      change G+(t-T-G)=t-T;omega] at w
    exact w
  have w := out (t-a.x.time)
  rw [Bank.challenge,if_neg (Nat.not_lt_of_ge before),←Rule30.run_add,
    show a.x.time-Bank.instant i j first+(t-a.x.time)=t-Bank.instant i j first by omega,
    show (t-a.x.time=a.y.time+9292)=(t=a.date) by apply propext;unfold date;omega] at w
  rw [Bank.challenge,if_neg low]
  exact w


/-- The original and edited scans have the same raw Y digits. The
second written Y word changes by one modulo its width for every Y. -/
theorem sensitive (one : a.x.amount=1) (lt : i<a.x.count)
    (e : a.x.bank.bits i=u++(d::v)) (first : Bool) :
    let x := a.input 2
    let y := run x a.x.time
    let alt := Bank.challenge x i u.length first
    let z := alt a.x.time
    Three.read y=0 ∧ Three.read z=2 ∧
    a.y.bank.operand y a.y.count=a.y.bank.operand z a.y.count ∧
    a.y.output y≠a.y.output z ∧
    a.y.output z+1=a.y.output y+(if a.y.amount=1 then a.y.modulus else 0) ∧
    (a.y.amount=1 → Bank.alarm.fires (run x a.date) ∧
      ∀ t, ¬Bank.alarm.fires (alt t)) := by
  obtain ⟨h,k,_⟩ := a.execute 2
  have s : a.x.next 2=0 := by rw [a.x.answer,one];rfl
  rw [s] at k
  obtain ⟨_,_,_,p,r,c⟩ := reroute one lt e first
  have bound : 1<a.y.modulus :=
    Nat.one_lt_two_pow (by have e := a.y.bank.nonempty a.y.more;unfold Section.bits Section.count;omega)
  have w := k.balance
  have z := r.balance
  simp only [Section.clears,show Section.units 2=2 by rfl,show Section.units 0=1 by rfl] at w z
  refine ⟨h.station.readout.trans s,p.2.readout,k.words.1.trans r.words.1.symm,?_,?_,?_⟩
  · split at w <;> split at z <;> omega
  · split at w <;> split at z <;> split <;> omega
  intro y
  refine ⟨(a.exact_time _).mpr ⟨rfl,by omega⟩,?_⟩
  intro t
  rw [c]
  omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Tandem.Test
