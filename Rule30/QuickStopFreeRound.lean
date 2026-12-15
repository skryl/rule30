import Rule30.QuickStopFreeTable

/-! A trial is an ordinary eleven-tick piece of a Rule 30 orbit.
The first six eastern cells reappear on every unsuccessful trial.
The next five are read afresh and have no prescribed values. -/
namespace Rule30.Quick.Stop.Free

def move (x : Row) : Row := fun i => x (i-1)

def rail (t : Nat) : Decade.Rail := fun i => (field t (i+1)).1

def Armed (x : Row) :=
  (∀ i : Nat,x (-↑i)=(field 0 i).1) ∧ low x%64=14

def word (x : Row) := (low (move x) >>> 7) % 32

def hit (x : Row) := test (word x)

theorem bit (x : Row) {i : Nat} (h : i<5) : (word x).testBit i=x (7+↑i) := by
  rw [word,show 32=2^5 by decide,Nat.testBit_mod_two_pow,decide_eq_true h,
    Bool.true_and,Nat.testBit_shiftRight,low_bit _ (by omega),move]
  congr 1;omega

private theorem rewind (t : Nat) : Decade.pull (rail (t+1)) (field t 1)=rail t := by
  have g (i : Nat) : Decade.pairs (rail (t+1)) (field t 1) i=field t (i+1) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Decade.pairs,ih,backward t (i+1)];rfl
  funext i
  exact congrArg Prod.fst (g i)

theorem low_split (x : Row) :
    low (move x)%256=(x 0).toNat+2*(low x%128) := by
  have a : low (move x)/2%128=low x%128 := by
    apply Twenty.equal_mod (n:=7)
    intro i h
    rw [←Nat.testBit_succ,low_bit _ (by omega),low_bit _ (by omega),move]
    congr 1;omega
  have b : (low (move x)).testBit 0=x 0 := low_bit _ (i:=0) (by decide)
  rw [Nat.testBit_zero] at b
  cases e : x 0 <;> rw [e] at b <;> simp at b ⊢ <;> omega

theorem Armed.base {x : Row} (a : Armed x) :
    low (move x)%128=29 := by
  have m := low_split x
  rw [show x 0=(field 0 0).1 from a.1 0,show (field 0 0).1=true by decide] at m
  have c := a.2
  simp at m;omega

private theorem load {x : Row} (a : Armed x) :
    Ready (rail 0) (layer (hit x) 0) (move x) := by
  constructor
  · intro i
    unfold move rail
    rw [show -(i:Int)-1= -↑(i+1:Nat) by omega,a.1]
  let k := low (move x)
  let j : Fin 128 := ⟨k / 128 % 128,by omega⟩
  have e : k%16384=29+128*j.val := by
    have v : k%128=29 := a.base
    change k%16384=29+128*(k/128%128)
    omega
  have g : gate (29+128*j.val)=hit x := by
    rw [←e]
    change gate (k%16384)=gate k
    unfold gate
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    congr 1;omega
  have u := enter j
  dsimp only at u
  rw [g] at u
  refine ⟨⟨offset j.val,u.1⟩,?_⟩
  have d : (layer (hit x) 0).width=14 := by cases hit x <;> rfl
  rw [d]
  exact e.trans u.2

theorem round {x : Row} (a : Armed x) {t : Nat} (h : t≤cycles (hit x)) :
    Ready (rail t) (layer (hit x) t) (move (run x t)) := by
  induction t with
  | zero => exact load a
  | succ t ih =>
    have v := ih (by omega)
    rw [←rewind] at v
    have p := checked (hit x) ⟨t,h⟩
    have s : move (run x (t+1))=step (move (run x t)) := by
      funext i
      simp only [move,run,step,show i-1+1=i+1-1 by omega]
    rw [s]
    exact v.tick p.1 p.2

theorem Armed.read {x : Row} (a : Armed x) {t : Nat} (h : t<11) :
    run x t 3=(if t=10 then hit x else (0x1f5:Nat).testBit t) ∧
    (t=9 → run x t 4=hit x) := by
  have l : t≤cycles (hit x) := by unfold cycles;split <;> omega
  obtain ⟨j,v⟩ := (round a l).2
  have p := sample (hit x) ⟨t,h⟩
  have d : 5≤(layer (hit x) t).width := p.1
  have g (i : Nat) (e : i<5) :
      run x t ↑i=((layer (hit x) t).get j.val).testBit i := by
    rw [←v,←Agree.truncate _ _ i (by omega),low_bit _ (by omega),move]
    congr 1;omega
  rw [show (3:Int)=↑(3:Nat) by decide,g _ (by decide),
    show (4:Int)=↑(4:Nat) by decide,g _ (by decide)]
  exact p.2 j

end Rule30.Quick.Stop.Free
