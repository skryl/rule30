import Rule30.DiamondBroadcast

/-!
A single changed low result controls the simultaneous write on all
higher-indexed addresses in a requested finite interval. Both the
old high data and their newly written values are observed on the
same two successive rows in the two experiments.
-/
namespace Rule30.Diamond
open Diagonal.Packets
open Ground (right)
open Forward (put)

private theorem support_trial (k : Nat) (z : Bool) :
    ∀ j>(75:Int)+↑(clock k+110:Nat), low_trial k z j=false := by
  intro i h
  let t := clock k+110
  have a := Cascade.ahead (seed constant true) 75 (fun j e => blank _ _ _ (by omega))
    t (75+t-i) (by unfold t;omega)
  rw [Cascade.frame,show (75:Int)+↑t-(75+t-i)=i by omega] at a
  rw [low_trial,put,if_neg (by unfold index clock at *;omega)]
  exact a

theorem low_visits (k : Nat) (z : Bool) (s : Nat) (h : k<s) :
    let r := low_trial k z
    let t := clock k+110
    run r (clock s+47-t) (index s+46)=false ∧
    run r (clock s+48-t) (index s+47)=z := by
  let l := s-(k+1)
  have a := (chain k z z).2.2.2 l
  have e := a.2.1
  have d := a.2.2.2
  rw [← run_add,show index (k+1)+index l=index s by unfold index l;omega] at e d
  dsimp only
  rw [show clock s+47-(clock k+110)=178+(clock l+47) by unfold clock l;omega,
      show clock s+48-(clock k+110)=178+(clock l+48) by unfold clock l;omega]
  exact ⟨e,d⟩

private theorem align_low (k : Nat) (z : Bool) (s m t : Nat)
    (d : Nat) (h : k<s) (eq : t=clock s+span s*m) :
    let r := low_trial k z
    let a := clock k+110
    run r (t+d-a) (ray s-1+↑(t+d:Nat))=
      run r (clock s+d-a) (index s-1+↑d) := by
  intro r a
  have l : a≤clock s := by unfold a clock;omega
  have e (b : Nat) :
      run r (clock s+d-a+span s*b) (ray s-1+↑(clock s+span s*b+d:Nat))=
      run r (clock s+d-a) (index s-1+↑d) := by
    induction b with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero,position]
      congr 1;omega
    | succ b ih =>
      let u := clock s+d-a+span s*b
      have p := Cascade.prefix_period r (75+a) (support_trial k z) (512+436*s) u
        (76-ray s) (by unfold ray;omega)
      unfold Cascade.frame at p
      rw [Nat.mul_succ,← Nat.add_assoc (clock s+d-a),← ih]
      rw [show (75:Int)+↑a+↑(u+2^(512+436*s):Nat)-(76-ray s)=
          ray s-1+↑(clock s+(span s*b+span s)+d:Nat) by unfold u span;omega,
        show (75:Int)+↑a+↑u-(76-ray s)=ray s-1+↑(clock s+span s*b+d:Nat)
          by unfold u;omega] at p
      exact p
  rw [eq,show clock s+span s*m+d-a=clock s+d-a+span s*m by omega]
  exact e m

theorem low_fan (k : Nat) (z : Bool) (m : Nat) {n i : Nat} (start : k<slot i)
    (le : i≤n) :
    let t := date n m
    let j := ray (slot i)-1
    let r := low_trial k z
    let a := clock k+110
    run r (t+47-a) (j+↑(t+47:Nat))=false ∧
    run r (t+48-a) (j+↑(t+48:Nat))=z := by
  have u := monotone le
  have d : span (slot i) ∣ span (slot n) :=
    Nat.pow_dvd_pow 2 (by omega : 512+436*slot i≤512+436*slot n)
  obtain ⟨b,hb⟩ := Nat.dvd_add (align le) (Nat.dvd_mul_right_of_dvd d m)
  have eq : date n m=clock (slot i)+span (slot i)*b := by unfold date clock at *;omega
  dsimp only
  rw [align_low k z _ b _ 47 start eq,align_low k z _ b _ 48 start eq,
      show index (slot i)-1+↑(47:Nat)=index (slot i)+46 by omega,
      show index (slot i)-1+↑(48:Nat)=index (slot i)+47 by omega]
  exact low_visits k z _ start

end Rule30.Diamond
