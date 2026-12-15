import Rule30.HiddenTileDrumSpeed

/-! Every phase of the reference solution has a unique predecessor.
A periodic eastern tail and a silent detector therefore force
the entire initial row to equal the reference field. -/
namespace Rule30.HiddenTile.Drum.Retreat
open Center (word_bit)
open Center.Reverse (short invert invert_ok)
open Center.Reverse renaming word → segment

set_option maxHeartbeats 10000000 in
theorem sync : ∀ p : Fin 91, ∀ b : Fin 4,
    (invert (segment (field (p.val+1)) 1 16) b.val 16).testBit 0=field p.val 0 := by
  decide +kernel

variable {x : Row} {t r p : Nat}

theorem predecessor (h : step x=field (t+1)) : x=field t := by
  funext i
  let q := ((↑t+7*i)%91).toNat
  have v : (↑q:Int)=(↑t+7*i)%91 := by unfold q;omega
  have u : segment (step x) (i+1) 16=segment (field (q+1)) 1 16 := by
    rw [h]
    have a (n : Nat) (j : Int) :
        segment (field (t+1)) (i+j) n=segment (field (q+1)) j n := by
      induction n generalizing j with
      | zero => rfl
      | succ n ih =>
        rw [segment,segment,show i+j+1=i+(j+1) by omega,ih,
          congruent (t:=t+1) (i:=i+j) (u:=q+1) (j:=j) (by omega)]
    exact a _ _
  have y := sync ⟨q,by omega⟩ ⟨segment x (i+16) 2,short ..⟩
  dsimp only at y
  rw [←u] at y
  have k : invert (segment (step x) (i+1) 16) (segment x (i+16) 2) 16=
      segment x i (16+2) := invert_ok x i 16
  rw [k,word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at y
  exact y.trans (congruent (by omega))

theorem rewind (h : run x t=field t) : x=field 0 := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (predecessor h)

def East (x : Row) (r p : Nat) :=
  ∀ i : Int, ↑r≤i → x (i+↑p)=x i

theorem East.after (h : East x r p) (t : Nat) : East (run x t) (r+t) p := by
  induction t with
  | zero => simpa [run]
  | succ t ih =>
    intro i l
    rw [run,step,step,show i+↑p-1=i-1+↑p by omega,
      show i+↑p+1=i+1+↑p by omega,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem East.multiple (h : East x r p) (n : Nat) : East x r (n*p) := by
  induction n with
  | zero => intro i _;simp
  | succ n ih =>
    intro i l
    rw [Nat.succ_mul,Int.natCast_add,←Int.add_assoc,h _ (by omega),ih i l]

theorem Hush.equal (a : Hush x (r+13*p+2*(7*(r+13*p)/5))) (e : East x r p) (l : 0<p) : x=field 0 := by
  let t := 7*(r+13*p)/5
  have h := (e.after t).multiple 13
  have c : ∀ j : Nat, run x t j=field t j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases g : j<r+t+13*p
      · exact a.fast (r:=25) (by unfold t at *;omega) a.1 (by unfold t at *;omega)
      let k := j-13*p
      have v : k<j := by unfold k;omega
      have w := h k (by unfold k;omega)
      rw [show (↑k:Int)+↑(13*p)=↑j by unfold k;omega,ih _ v] at w
      exact w.trans (congruent (by unfold k;omega))
  apply rewind (t:=t)
  funext i
  by_cases g : i<16
  · exact a.west t (by unfold t;omega) i g
  have u := c i.toNat
  rwa [show (↑i.toNat:Int)=i by omega] at u

theorem Silent.equal (a : Silent x) (e : East x r p) (l : 0<p) : x=field 0 :=
  Hush.equal (a.hush _) e l

theorem byDeadline (h : Before x (field 0) 25) (e : East x r p) (l : 0<p) :
    alarm.eventually x ↔ ∃ t≤27*(r+13*p)+134, alarm.fires (run x t) := by
  constructor
  · rintro ⟨t,f⟩
    apply Classical.byContradiction
    intro no
    have a : Hush x (r+13*p+2*(7*(r+13*p)/5)) :=
      ⟨h,fun i u b => no ⟨i,by omega,b⟩⟩
    have c : ∀ u, run x u=field u := by
      intro u
      induction u with
      | zero => exact a.equal e l
      | succ t ih => rw [run,ih,advance]
    rw [c t,firing] at f
    exact quiet t f
  rintro ⟨t,_,f⟩
  exact ⟨t,f⟩

theorem unchanged (t : Nat) : run (field 0) t=field t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,advance]

theorem classifies (h : Before x (field 0) 25) (e : East x r p) (l : 0<p) :
    alarm.eventually x ↔ x≠field 0 := by
  constructor
  · rintro ⟨t,f⟩ b
    rw [b,unchanged,firing] at f
    exact quiet t f
  intro diff
  exact Classical.byContradiction fun no => diff (Silent.equal ⟨h,no⟩ e l)

theorem installed (e : Encoding) (w : List Bool) :
    East (e.row w) ((e.start w).toNat+(e.data w).length) e.right.bits.length := by
  intro i l
  rw [Encoding.row,if_neg (by omega),dif_neg (by omega),Encoding.row,if_neg (by omega),
    dif_neg (by omega),show (i+↑e.right.bits.length-e.start w).toNat-(e.data w).length=
      (i-e.start w).toNat-(e.data w).length+e.right.bits.length by omega,Period.read,Period.read]
  simp only [Nat.add_mod_right]

theorem encoding (e : Encoding) (w : List Bool) (h : Before (e.row w) (field 0) 25) :
    alarm.eventually (e.row w) ↔ e.row w≠field 0 :=
  classifies h (installed e w) e.right.positive

end Rule30.HiddenTile.Drum.Retreat
