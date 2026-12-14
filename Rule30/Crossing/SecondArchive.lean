import Rule30.Crossing.SecondContinuation

/-!
After the initialized word the same orbit creates unboundedly many
simultaneously readable copies of its computed result. A diagnostic
edit of the first late write affects every copy after any chosen
number of intervening records.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def span (r k : Nat) := 6+80*r+24*(k+1)
def gap (r k : Nat) := 2^(span r k)
def address (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => address r n + gap r (address r n)
def ray (r i : Nat) : Int := -24*(address r i+1:Int)
def lane (x : Row) (r n i t : Nat) :=
  atSite (front x (15*address r n+t)) (ray r i)

def Upper (x : Row) (r : Nat) := ∀ j : Int, 5+80*r<j → x j = false

variable {x : Row} {s : Pair} {r i n : Nat}

theorem monotone (r : Nat) (le : i ≤ n) : address r i ≤ address r n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [address];omega

theorem separate (r : Nat) (lt : i<n) : ray r n + 5 < ray r i := by
  have h := monotone r lt
  have p : 0 < gap r (address r i) := Nat.pow_pos (by decide)
  rw [address] at h
  unfold ray;omega

theorem divides (r : Nat) (le : i ≤ n) :
    gap r (address r i) ∣ 15*(address r n-address r i) := by
  induction le with
  | refl => simp
  | @step n le ih =>
    have lt := monotone r le
    have d : gap r (address r i) ∣ gap r (address r n) :=
      Nat.pow_dvd_pow 2 (by unfold span;omega)
    rw [address,show address r n+gap r (address r n)-address r i=
      address r n-address r i+gap r (address r n) by omega,Nat.mul_add]
    exact Nat.dvd_add ih (Nat.dvd_trans d (Nat.dvd_mul_left _ _))

theorem simultaneous (h : Upper x r) (le : i ≤ n) (t : Nat) (j : Int) (lo : 0 ≤ j) :
    lane x r n i t j = lane x r i i t j := by
  obtain ⟨k,e⟩ := divides r le
  have lt := monotone r le
  let b : Int := 5+80*r
  have once (u : Nat) :
      front x (u+gap r (address r i)) (ray r i+j) = front x u (ray r i+j) := by
    have eq (a : Nat) : Cascade.frame x b a (b-(ray r i+j)) = front x a (ray r i+j) := by
      rw [Cascade.frame,front];congr 1;omega
    rw [←eq,←eq]
    exact Cascade.prefix_period x b h (span r (address r i)) u _ (by unfold span ray b;omega)
  let u := 15*address r i+t
  have q (m : Nat) : front x (u+gap r (address r i)*m) (ray r i+j) =
      front x u (ray r i+j) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ,←Nat.add_assoc,once,ih]
  have p := q k
  rw [←e,show u+15*(address r n-address r i) = 15*address r n+t by unfold u;omega] at p
  exact p

theorem growing (h : Ready x s) (blank : Upper x r) (le : i ≤ n) :
    Switch.bank (lane x r n i 2) true true ∧
    Switch.bank (lane x r n i 15) s.1 s.2 := by
  have a := (h.all (address r i)).preload
  have b := (h.all (address r i+1)).2.1
  have l : before (shift x (address r i)) = lane x r i i 2 := by
    rw [before,shift,lane,Connect.local_eq,←combine]
    funext j;rw [atSite,atSite,atSite];congr 1;unfold ray;omega
  have e : shift x (address r i+1) = lane x r i i 15 := by
    rw [shift,lane,Nat.mul_succ]
    congr 1
  rw [l] at a
  rw [e] at b
  constructor
  · intro j hj
    rw [simultaneous blank le _ _ (by omega)]
    exact a j hj
  intro j hj
  rw [simultaneous blank le _ _ (by omega)]
  exact b j hj

theorem Upper.stage (h : Upper x r) (k : Nat) : Upper (Waves.stage x k) (r+k) := by
  intro j hj
  have a := Cascade.ahead x (5+80*r) h (50*k) (5+80*r-(-80*(k:Int)+j)) (by omega)
  rw [Cascade.frame,show (5+80*(r:Int))+↑(50*k)-(5+80*r-(-80*(k:Int)+j))=
      (-80*(k:Int)+j)+↑(50*k) by omega] at a
  exact a

theorem source_upper (s : Pair) (ps : List Pair) : Upper (seed s ps) 0 := by
  intro j hj
  exact (fixed_tails s ps).2 j (by omega)

theorem archive (hs : Live s) (ps : List Pair) (le : i ≤ n) :
    let t := send s ps
    let k := (padded ps).length
    let y := stage (seed s ps) k
    Switch.bank (lane y k n i 2) true true ∧
    Switch.bank (lane y k n i 15) t.1 t.2 := by
  have h := endless hs ps 0
  rw [shift_zero] at h
  have q := (source_upper s ps).stage (padded ps).length
  rw [Nat.zero_add] at q
  exact growing h q le

theorem altered_upper (h : Upper x 0) (m : Bool) :
    Upper (out x clean (false,m)) 1 := by
  have q (j : Int) (hi : 28<j) : alter x false m j = false := by
    have r := Cascade.ahead x 5 (fun i hj => h _ (by omega)) 23 (5+23-j) (by omega)
    rw [Cascade.frame,show (5:Int)+↑(23:Nat)-(5+23-j)=j by omega] at r
    simp [alter,Switch.tap,r,show j≠-7 by omega]
  intro j hj
  have a := Cascade.ahead _ 28 q 27 (28+27-(-30+j)) (by omega)
  rw [Cascade.frame,show (28:Int)+↑(27:Nat)-(28+27-(-30+j))= -30+j by omega] at a
  exact (after_edit x false m 0 j).trans a

def job (a b : Bool) (ps : List Pair) := layout ((a,b)::ps)

theorem changed (v a b : Bool) (ps : List Pair) (m : Bool) (le : i ≤ n) :
    let k := (padded (job a b ps)).length
    let x := seed (true,v) (job a b ps)
    let y := stage (out x clean (false,m)) (k-1)
    Ready y (true,parity (v ^^ m ^^ b) ps) ∧
    Switch.bank (lane y k n i 2) true true ∧
    Switch.bank (lane y k n i 15) true (parity (v ^^ m ^^ b) ps) := by
  let k := (padded (job a b ps)).length
  let x := seed (true,v) (job a b ps)
  let tail := rest a b ++ layout ps
  have len : k = (tail ++ pads (job a b ps).length).length+1 := by
    unfold k padded
    rw [show job a b ps=(a,true)::tail from rfl,List.cons_append,List.length_cons]
  have h := init (true,v) (job a b ps)
  change Carry x (true,v) ((a,true)::(tail ++ pads (job a b ps).length)) at h
  have e := (h.pass clean (false,m)).2.2.2
  have z : dispatch (earlier (true,v) (a,true) clean)
      (later (true,v) (earlier (true,v) (a,true) clean) (false,m)) =
      router a (v ^^ m) := by cases a <;> cases v <;> cases m <;> decide
  rw [z] at e
  have r := e.endless (by unfold Live;cases a <;> cases v <;> cases m <;> decide)
  rw [show tail=rest a b ++ layout ps from rfl,send_append,return_bit,carried] at r
  have q : Ready (stage (out x clean (false,m)) (k-1))
      (true,parity (v ^^ m ^^ b) ps) := by
    rw [len,Nat.add_sub_cancel];exact r
  have u := (altered_upper (source_upper (true,v) (job a b ps)) m).stage (k-1)
  rw [show 1+(k-1)=k by omega] at u
  exact ⟨q,growing q u le⟩

end Rule30.PhaseReader.Memory.Route.Waves.Dock
