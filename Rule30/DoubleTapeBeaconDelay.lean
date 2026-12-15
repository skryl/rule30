import Rule30.DoubleTapeBeacon

/-! A delay composed by inverse loading still has a long literal
zero interval. Two of these columns cannot stay dark forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
open Ruler
open Routing.Op (LeftEq)
open Two.Feedback.Five
set_option Elab.async false

variable {x y : Row} {n : Nat}

private theorem clear (p : x (-2)=false) (q : x (-1)=false)
    (v : ∀ j : Int, -↑n≤j → j<0 → Guarded.after x 1 2 j=false) :
    ∀ i : Int, -↑n-2≤i → i<0 → x i=false := by
  have step (k : Nat) (u : k≤n) : x (-↑k-2)=false ∧ x (-↑k-1)=false := by
    induction k with
    | zero => simpa using And.intro p q
    | succ k ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have z := v (-↑(k+1:Nat)) (by omega) (by omega)
      rw [Guarded.after,shift,tick,
        show -↑(k+1:Nat)+ -↑(2:Nat)+1= -↑k-2 by omega,
        show -↑(k+1:Nat)+ -↑(2:Nat)+2= -↑k-1 by omega,a,b] at z
      exact ⟨by simpa using z,by rw [show -↑(k+1:Nat)-1= -↑k-2 by omega,a]⟩
  intro i lo hi
  by_cases e : i= -1
  · exact e.symm ▸ q
  have r := (step (-i-2).toNat (by omega)).1
  rwa [show -↑(-i-2).toNat-2=i by omega] at r

theorem zeros (a : LeftEq x (Guarded.compile (Guarded.delay n) y)) (g : x 1=true) :
    ∀ i : Int, -2*↑n≤i → i<0 → x i=false := by
  induction n generalizing x with
  | zero => intro i lo hi;omega
  | succ n ih =>
    rw [Guarded.delay,List.replicate_succ,←Guarded.delay,Guarded.compile] at a
    let op : Routing.Op := ⟨1,2,0,1⟩
    have p : op.Safe := by constructor <;> decide +kernel
    have e : LeftEq x (op.load (Guarded.compile (Guarded.delay n) y)) := a
    have u := (Routing.Op.readied p e).1
    obtain ⟨_,b,_,z⟩ := Guarded.west.send a g
    have d := ih (x:=Guarded.after x 1 2) b z
    have f : x (-2)=false := by simpa [op] using (u 0 (by decide)).symm
    have r : x (-1)=false := by simpa [op] using (u 1 (by decide)).symm
    intro i lo hi
    exact clear (n:=2*n) f r (fun j jl jh => d j (by omega) jh) i (by omega) hi

def watch (x : Row) (t : Nat) := (run x t (-14000),run x t (-13999))

theorem Ready.dark (h : Ready x) : watch x 1314=(false,false) := by
  have a := (Ring.body.send h.input h.2).2.1
  rw [time] at a
  have z := zeros (n:=6703) (y:=route 14 material) a.1 a.2.2
  have p := z (-12961) (by decide) (by decide)
  have q := z (-12960) (by decide) (by decide)
  rw [Guarded.after,shift,frame,show (-12961:Int)+ -↑(2353:Nat)+↑(1314:Nat)= -14000 by decide] at p
  rw [Guarded.after,shift,frame,show (-12960:Int)+ -↑(2353:Nat)+↑(1314:Nat)= -13999 by decide] at q
  rw [watch,p,q]

private theorem darkEast (i : Int)
    (h : ∀ t, run x t i=false ∧ run x t (i+1)=false) :
    ∀ n : Nat, ∀ t, run x t (i+n)=false ∧ run x t (i+n+1)=false := by
  intro n
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro t
    have b := (ih (t+1)).2
    rw [run,Rule30.step,localRule,Int.add_sub_cancel,(ih t).1,(ih t).2] at b
    rw [show i+↑(n+1:Nat)=i+n+1 by omega]
    exact ⟨(ih t).2,by simpa using b⟩

theorem watch.varies (g : x 1=true) {u : Nat} (d : watch x u=(false,false))
    (a : ∀ t, watch x t=watch x 0) : False := by
  have z (t : Nat) : run x t (-14000)=false ∧ run x t (-13999)=false := by
    have e := (a t).trans ((a u).symm.trans d)
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  have r : x 1=false := (darkEast (x:=x) (-14000) z 14001 0).1
  exact Bool.false_ne_true (r.symm.trans g)

theorem Ready.varies (h : Ready x) (a : ∀ t, watch x t=watch x 0) : False :=
  watch.varies h.2 h.dark a

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
