import Rule30.BobbinTritGateEnable

/-! On two unedited physical runs, the first output command can
have exactly the same queue tail and opposite head. It starts
a permanent difference in later answers and in growth rates. -/
namespace Rule30.ForwardLoom.Bobbin.Trit.Gate
open HiddenTile.Ivy.Fifo (Word line)
open Fifo (phase)
open Weft (Port)
set_option Elab.async false
set_option maxRecDepth 12000

variable (a b : Bool) (f : Word → Bool) (x : Word)

def whenAt (live : Bool) := if live then on a b f x else off a b f x

theorem switch (e : f x=false) (live : Bool) (r : Nat) :
    let c := enable f
    let y := [a,b,live]
    let j := whenAt a b f x live (3*r)
    let k := whenAt a b f x live (3*r+1)
    Seen c x y (j+first r) 2 a ∧ Seen c x y (j+second r) 2 b ∧
      Seen c x y (k+third r) 2 (live && nor a b) := by
  cases live with
  | true =>
    have g : (enable f).code x [a,b,true]=raw (wire a b (counterweight a b)) := rfl
    have v := (repeated _ _ _ (show (enable f).accept x=false from e) g r).2.2
    rw [Bool.true_and]
    exact v
  | false =>
    have g := disabled a b f x e (3*r)
    have v := disabled a b f x e (3*r+1)
    have u := quietInputs (r:=r) g.1 g.2
    have h : ∃d w,counterweight a b=d::w := ⟨_,_,rfl⟩
    obtain ⟨d,w,z⟩ := h
    rw [z] at v
    have m := quietOutput (r:=r) (by decide) v.1 v.2
    exact ⟨observes (enable f) _ _ e u.1,observes (enable f) _ _ e u.2,
      observes (enable f) _ _ e m⟩

theorem widening (e : f x=false) (n : Nat) :
    let c := enable f
    let u := line source (Weft.seed c.task x [a,b,true]) (on a b f x n)
    let v := line source (Weft.seed c.task x [a,b,false]) (off a b f x n)
    u.length=width 3 n ∧ v.length+5*((n+1)/3)=u.length ∧ n<v.length := by
  dsimp only
  rw [(enabled a b f x e n).2,(disabled a b f x e n).2,balanced]
  have h := sizes a b n
  refine ⟨rfl,h,?_⟩
  unfold width at h
  omega

theorem later (e : f x=false) (live : Bool) (n : Nat) :
    n<Weft.time (enable f).task x [a,b,live] (whenAt a b f x live n) := by
  refine Nat.lt_of_lt_of_le ?_ (Weft.elapsed (enable f).task x [a,b,live] e _)
  have h : 0<key a b f x := by unfold key start Port.offset;omega
  cases live
  · change n<after a b (counterweight a b) 3 (key a b f x) n
    induction n with
    | zero => exact h
    | succ n ih =>
      have v := sizes a b n
      unfold width at v
      rw [after]
      omega
  have u := late (key a b f x) (v:=program a b) (List.cons_ne_nil _ _) n
  change n<time (key a b f x) (program a b) n
  omega

def contact := on false false f x 1+third 0

theorem matched (e : f x=false) :
    let c := enable f
    let u := [false,false,true]
    let v := [false,false,false]
    let j := contact f x
    let p := Weft.seed c.task x u
    let q := Weft.seed c.task x v
    ∃w,line source p j=true::w ∧ line source q j=false::w ∧
      line source p (j+1)=w++X ∧ line source q (j+1)=w := by
  let l := layer (front false false) 1++[false,false,true]
  let r := false::(guard++layer (counterweight false false) 1)
  let j := on false false f x 1
  have u := enabled false false f x e 1
  have v := disabled false false f x e 1
  rw [←startSame] at v
  have a : layer (program false false) 1=l++(true::r) := rfl
  have b : muted false false (counterweight false false) 3 1=l++(false::r) := rfl
  have g := Fifo.sweep (u.2.trans a)
  have h := Fifo.sweep (v.2.trans b)
  rw [List.cons_append,show l.length=third 0 from rfl] at g h
  have t : phase (on false false f x 1+third 0)=2 := by
    have s : j%5=4 := congrArg Fin.val u.1
    apply Fin.ext
    change (j+33)%5=2
    omega
  refine ⟨_,g,h,?_,?_⟩
  · rw [HiddenTile.Ivy.Fifo.tick,contact,g,Weft.phaseX t]
    rfl
  rw [HiddenTile.Ivy.Fifo.tick,contact,h]
  rfl

private theorem unequal {p : Weft.Task} {x u v w : Word} {j : Nat}
    (l : u.length=v.length)
    (g : line source (Weft.seed p x u) j=true::w)
    (h : line source (Weft.seed p x v) j=false::w) :
    Weft.row p x u≠Weft.row p x v := by
  intro z
  rw [Weft.inject p x u v l z,h] at g
  exact Bool.false_ne_true (List.cons.inj g).1

theorem contrast (e : f x=false) :
    let c := enable f
    let u := [false,false,true]
    let v := [false,false,false]
    let j := contact f x
    Weft.row c.task x u≠Weft.row c.task x v ∧ Weft.Distinct c.task x u v j ∧
    ∃w,Weft.seen c.task x u j (true::w) ∧ Weft.seen c.task x v j (false::w) ∧
      Weft.seen c.task x u (j+1) (w++X) ∧ Weft.seen c.task x v (j+1) w := by
  let p := (enable f).task
  let u := [false,false,true]
  let v := [false,false,false]
  have a := Weft.forever p x u e
  have b := Weft.forever p x v e
  obtain ⟨w,g,h,k,l⟩ := matched f x e
  exact ⟨unequal rfl g h,Weft.separate p x u v e rfl (b:=true) (d:=false)
    ⟨w,g⟩ ⟨w,h⟩ (by decide),w,Weft.read p x u (a _) g,Weft.read p x v (b _) h,
    Weft.read p x u (a _) k,Weft.read p x v (b _) l⟩

end Rule30.ForwardLoom.Bobbin.Trit.Gate
