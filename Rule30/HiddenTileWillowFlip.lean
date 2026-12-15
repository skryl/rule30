import Rule30.HiddenTileWillowWriter

/-! The child tap sits eleven sites below the packet. Changing
that interior bit preserves the entire controller after this
command. The two commands expose the same lower pair history. -/
namespace Rule30.HiddenTile.Willow
open Two.Feedback.Control.Dense (load cmd shielded)
open Two.Feedback.Five (packet)
open Routing.Op (LeftEq readied ready recover)
open Ruler (frame)
open Watched.Control.Motion.Vault.Ray (walk hop_bit)
open Mast (flip)

def code (i : Slot) (b : Bool) := 2^19*packet (held i)+key b

variable {x y : Row} {b : Bool} {i : Slot} {j t z : Nat}

theorem equipped (g : Mouth x i b y) : Strip x (-19) 27 (code i b) := by
  have h0 := trail.safe b
  rw [trail,List.all_cons,Bool.and_eq_true] at h0
  have p := h0.1
  have h := (readied (x:=x) (shielded p)
    (y:=load [140453,140453,140453] y) g.base).1
  have a : Strip x (-19) 19 (key b) := fun j l => (h j l).symm
  have q : Strip x 0 8 (packet (held i)) := fun j l => (g.data j l).symm
  exact Pace.join (j:=0) (l:=19) a q (by cases b <;> decide)

private theorem toggled (g : Mouth x i b y) :
    Strip (flip x (-11)) (-19) 27 (code i (!b)) := by
  have a : code i (!b)=code i b ^^^ 2^8 :=
    (by decide : ∀j s,code j (!s)=code j s ^^^ 2^8) _ _
  intro u l
  rw [Mast.flip,equipped g _ l,a,Nat.testBit_xor,Nat.testBit_two_pow]
  by_cases h : u=8
  · subst u;simp
  simp [h,show 8≠u by omega,show (-19:Int)+↑u≠ -11 by omega]

private theorem stripStep (a : Strip x (-19) 27 z) (h : j+2*t<27) :
    frame x t (-19+↑j)=(walk z t).testBit j := by
  induction t generalizing j with
  | zero => rw [Ruler.origin,walk];exact a j (by omega)
  | succ t ih =>
    rw [advance,walk,hop_bit,ih (by omega),
      show (-19:Int)+↑j+1= -19+↑(j+1:Nat) by omega,
      show (-19:Int)+↑j+2= -19+↑(j+2:Nat) by omega,ih (by omega),ih (by omega)]

private theorem common : ∀i : Slot,∀b,∀t : Fin 13,∀j : Fin 2,
    (walk (code i (!b)) t.val).testBit j.val=(walk (code i b) t.val).testBit j.val := by
  decide +kernel

theorem shield (g : Mouth x i b y) (l : t≤13) :
    ∀j< -19,frame (flip x (-11)) t j=frame x t j := by
  induction t with
  | zero =>
    intro j u
    rw [Ruler.origin,Ruler.origin,Mast.flip,if_neg (by omega)]
  | succ t ih =>
    intro j u
    have a (k : Int) (v : k< -17) : frame (flip x (-11)) t k=frame x t k := by
      by_cases p : k< -19
      · exact ih (by omega) _ p
      rw [show k= -19+↑(k+19).toNat by omega,
        stripStep (toggled g) (by omega),stripStep (equipped g) (by omega)]
      exact common i b ⟨t,by omega⟩ ⟨(k+19).toNat,by omega⟩
    rw [Ruler.add,Ruler.add,Rotor.tick,Rotor.tick,a _ (by omega),a _ (by omega),a _ (by omega)]

theorem Mouth.swap (g : Mouth x i b y) : Mouth (Mast.flip x (-11)) i (!b) y := by
  let v := load [140453,140453,140453] y
  have a (s : Bool) : (cmd (key s)).Safe := by
    have u := trail.safe s
    rw [trail,List.all_cons,Bool.and_eq_true] at u
    exact shielded u.1
  have t := readied (y:=v) (a b) g.base
  have k := ready (a (!b)) v
  have f : (cmd (key (!b))).Present (Mast.flip x (-11)) := by
    intro u l
    change u<19 at l
    change (key (!b)).testBit u=Mast.flip x (-11) (-19+↑u)
    rw [toggled g _ (by omega),code,Nat.testBit_two_pow_mul_add _
      (by cases b <;> decide),if_pos l]
  refine ⟨?_,?_⟩
  · intro j l
    apply recover (a (!b)) (n:=(-j).toNat) f k.1 _ j (by omega) l
    intro r _ m
    have e := shield g (Nat.le_refl 13) (r-19) (by omega)
    rw [frame,frame,show r-19+↑(13:Nat)=r+13-19 by omega] at e
    exact e.trans ((t.2 r m).trans (k.2 r m).symm)
  intro j l
  rw [Mast.flip,if_neg (by omega)]
  exact g.data j l

end Rule30.HiddenTile.Willow
