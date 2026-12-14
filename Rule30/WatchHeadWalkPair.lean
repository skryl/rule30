import Rule30.WatchHeadWalkDecode

/-!
The same full decoded array can lead to distinct bank choices on
the ordinary orbit. Conversely each individual bank bit is both set
and cleared infinitely often. The arithmetic rank still fixes the
entire sequence of transitions.
-/
namespace Rule30.HeadWalk

theorem equal (m : Layout) (h : Nat) (b : Bool) :
    (∀ j,record m (8*h) j b=record m (8*h+2) j b) ∧
    amount m (8*h) b=amount m (8*h+2) b := by
  have e : cell m 0 (8*h) b=cell m 0 (8*h+2) b := by
    rw [cell,cell,path,path,show 8*h%8=0 by omega,show (8*h+2)%8=2 by omega]
  have d : 8*h/4=(8*h+2)/4 := by omega
  constructor
  · intro j
    cases j with
    | zero => rw [record,record,bit_zero,bit_zero,e]
    | succ j => rw [record,record,bit_next,bit_next,d]
  rw [amount,amount,sum,sum m 0 (8*h+2),e,d]

private theorem turn (m : Layout) (e : m 0=true) (h : Nat) :
    Change m (8*h) 0 true true ∧ Change m (8*h+2) 0 false true ∧
    lane m 0 (8*h)=true ∧ lane m 0 (8*h+2)=false := by
  have f (n : Nat) (a : n%4<3) : Change m n 0 (lane m 0 n) (raise (m 0) n) :=
    revise _ (by simp) a
  have p := f (8*h) (by omega)
  have q := f (8*h+2) (by omega)
  have g : lane m 0 (8*h)=true ∧ lane m 0 (8*h+2)=false ∧
      raise (m 0) (8*h)=true ∧ raise (m 0) (8*h+2)=true := by
    unfold lane pick owner raise upper
    rw [e,show 8*h%4=0 by omega,show (8*h+2)%4=2 by omega,show 8*h%8=0 by omega,
      show (8*h+2)%8=2 by omega]
    decide
  rw [g.1,g.2.2.1] at p
  rw [g.2.1,g.2.2.2] at q
  exact ⟨p,q,g.1,g.2.1⟩

theorem fork (h : Nat) :
    source (8*h) (-4)=true ∧ source (8*h+2) (-4)=false ∧
    Change mode (8*h) 0 true true ∧ Change mode (8*h+2) 0 false true := by
  have f (n : Nat) (a : n%4=0 ∨ n%4=2) :
      source n (-4)=lane mode 0 n := by
    have p := (choose (k:=0) (q:=n) (n:=n) (by simp) (by omega)).1
    rw [decide_eq_false (by omega),(direct _).1] at p
    exact p
  obtain ⟨p,q,z,w⟩ := turn mode modes.1 h
  exact ⟨(f _ (by omega)).trans z,(f _ (by omega)).trans w,p,q⟩

def opcode (m r up : Bool) : Nat :=
  if up then if r then if m then 0 else 4 else 2
  else if r then 6 else if m then 4 else 1

theorem command (m : Layout) (k h : Nat) (b up : Bool) :
    let q := 8*h+opcode (m k) (b ^^ owner k) up
    Change m (visit k q) k b up := by
  let q := 8*h+opcode (m k) (b ^^ owner k) up
  have c : q%4<3 ∧ lane m k q=b ∧ raise (m k) q=up := by
    have table : ∀ e v r s : Bool,
        let i := opcode e (r ^^ v) s
        i<8 ∧ i%4<3 ∧ (pick e i ^^ v)=r ∧ raise e i=s := by decide +kernel
    obtain ⟨l,a,g,w⟩ := table (m k) (owner k) b up
    let i := opcode (m k) (b ^^ owner k) up
    have u : q%8=i := by unfold q i at *;omega
    have d : q%4=i%4 := by unfold q i at *;omega
    unfold lane pick raise upper
    have u2 : q%8=i%8 := u.trans (Nat.mod_eq_of_lt l).symm
    rw [u2,d]
    exact ⟨a,g,w⟩
  have p := revise m (k:=k) (q:=q) (at_visit _ _) c.1
  rw [c.2.1,c.2.2] at p
  exact p

theorem Machine.actions {x : Row} {t n : Nat} (e : Machine x t n)
    (k l : Nat) (b up : Bool) :
    ∃ d v,l<d ∧ Machine (run x (24*d)) (t+24*d) v ∧ Change mode v k b up := by
  let q := 8*(n+l+1)+opcode (mode k) (b ^^ owner k) up
  let v := visit k q
  have g : n+l<v := by
    have h := Nat.le_mul_of_pos_left (q+1) (size_pos k)
    have u := at_visit k q
    unfold v q at *
    omega
  have z := e.forever (v-n)
  rw [show n+(v-n)=v by omega] at z
  exact ⟨v-n,v,by omega,z,command mode k (n+l+1) b up⟩

end Rule30.HeadWalk
