import Rule30.DoubleTapePentRadixRegister

/-!
The two serial readings form a sufficient input. After independent
replacements a and b the emitted packet depends only on a and b.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
open Two.Feedback Control Routing.Op Rule30.Packet Rule30.Plan.Packed
set_option Elab.async false

variable {x y : Row} {s : State} {q : Bits} {a b : Bool}

theorem replace_same (h : x (-256)=a) : replace x a=x := by
  funext j
  rw [replace];split
  · rename_i d;rw [d,h]
  rfl

theorem replace_one (x : Row) (a : Bool) (j : Int) :
    replace x a j≠x j ↔ j= -256 ∧ x (-256)≠a := by
  by_cases l : j= -256
  · rw [l,replace];simp [ne_comm]
  simp [replace,l]

private theorem packed {k n v : Nat} {j : Int} (h : Has x j n v) (e : j+k= -256)
    (z : x (-256)=b) (a : Bool) :
    Has (replace x a) j n (v ^^^ ((b ^^ a).toNat <<< k)) := by
  by_cases w : b=a
  · rw [w] at z ⊢
    simpa [replace_same z] using h
  have m : replace x a=Recurrent.toggle x (-256) := by
    funext i
    by_cases l : i= -256
    · rw [l,replace,Recurrent.toggle,if_pos rfl,if_pos rfl,z]
      cases b <;> cases a <;> simp_all
    simp [l,replace,Recurrent.toggle]
  have u : (b ^^ a).toNat=1 := by cases b <;> cases a <;> simp_all
  rw [m,u,←e]
  exact Recurrent.changed h k

private def steps (q : Bits) := Stride.parse (if q.1=q.2 then "31" else "13")

private theorem capture (q : Bits) (a : Bool) :
    8<width q ∧ (code q).testBit 8=q.1 ∧
    Stride.checkSteps (data (a,q.2)) (low (a,q.2)) (width q)
      (code q ^^^ ((q.1 ^^ a).toNat <<< 8)) (steps q)=true ∧
    Stride.elapsed (steps q)=4 := by
  rcases q with ⟨l,r⟩;decide +revert +kernel

theorem First.read (h : First x y q) : x (-256)=q.1 := by
  obtain ⟨l,v,_⟩ := capture q false
  exact (h.data 8 l).symm.trans v

theorem First.accept (h : First x y q) (a : Bool) : Last (second x a) y (a,q.2) := by
  have v := packed (k:=8) h.data (by decide) h.read a
  have e := Stride.sound v (capture q a).2.2.1
  rw [(capture q a).2.2.2] at e
  refine ⟨e,?_⟩
  intro j hj
  rw [←h.lane _ hj,second,shift,shift]
  exact light_cone (fun i _ hi => if_neg (by omega))

private theorem received (q : Bits) (b : Bool) :
    4<low q ∧ (data q).testBit 4=q.2 ∧
      data q ^^^ ((q.2 ^^ b).toNat <<< 4)=data (q.1,b) ∧ low q=low (q.1,b) := by
  rcases q with ⟨l,r⟩;decide +revert +kernel

theorem Last.read (h : Last x y q) : x (-256)=q.2 := by
  obtain ⟨l,v,_⟩ := received q false
  exact (h.data 4 l).symm.trans v

theorem Last.accept (h : Last x y q) (b : Bool) : Last (replace x b) y (q.1,b) := by
  have v := packed (k:=4) h.data (by decide) h.read b
  rw [(received q b).2.2.1,(received q b).2.2.2] at v
  refine ⟨v,?_⟩
  intro j hj
  rw [←h.lane _ hj,shift,shift,replace,if_neg (by omega)]

theorem First.enter (h : First x y q) (v : Bits) : Last (write x v) y v :=
  (h.accept v.1).accept v.2

theorem First.natural (h : First x y q) : write x q=run x 4 := by
  rw [write,replace_same (h.accept q.1).read,second,replace_same h.read]

theorem First.fifo (h : First x y q) : x (-256)=q.1 ∧ run x 4 (-256)=q.2 := by
  have u := (h.enter q).read
  rw [h.natural] at u
  exact ⟨h.read,u⟩

private def plan (q : Bits) : Dense.Steps :=
  [[(6,"13333"),(8,"13333")],[(9,"31333"),(8,"13333")],
    [(7,"33133"),(9,"13333")],[(7,"33313"),(8,"33313")]][idx q]!

private theorem checked (q : Bits) :
    Five.check (number q) rest (plan q) (low q) (data q)=true := by
  rcases q with ⟨l,r⟩;decide +revert +kernel

theorem Last.packet (h : Last x y q) :
    Five.Held (shift (run x 26) (-272)) y (number q) := by
  have z : Has (shift x (-260)) 0 (low q) (Register.data q) := by
    intro i hi
    rw [h.data _ hi,shift];congr 1;omega
  have v := Five.run_all (s:=number q) (qs:=rest) (ps:=plan q)
    (by decide +kernel) h.lane z (checked q)
  have e : Recurrent.frame (shift x (-260)) 2=shift (run x 26) (-272) := by
    funext j
    change run (fun i => x (i-260)) 26 (j-12)=run x 26 _
    rw [Recurrent.translate];congr 1;omega
  rw [show rest.length=2 by rfl,e] at v
  exact v

theorem First.serial (h : First x y q) (v : Bits) :
    replace x v.1 (-256)=v.1 ∧ second x v.1 (-256)=q.2 ∧ write x v (-256)=v.2 ∧
      Five.Held (shift (run (write x v) 26) (-272)) y (number v) :=
  ⟨rfl,(h.accept v.1).read,rfl,(h.enter v).packet⟩

theorem distinct {v : Bits} (e : number v=number q) : v=q := by
  rcases v with ⟨a,b⟩;rcases q with ⟨u,w⟩;decide +revert +kernel

def device : Five.Device where
  tape := words
  action s := number (pair s)
  safe := safe
  run := by
    intro x y s h
    let z := fun j => x (j- -248)
    have u : Released z y s := by
      have e : shift z (-248)=x := by funext j;rw [shift];unfold z;congr 1;omega
      rw [Released,e];exact h
    have p := u.first
    have k := (p.enter (pair s)).packet
    rw [p.natural,←run_add,←run_add] at k
    have e : shift (run z 52) (-272)=Recurrent.frame x 4 := by
      funext j
      change run (fun k => x (k- -248)) 52 (j-272)=run x 52 (j-24)
      rw [Recurrent.translate];congr 1;omega
    rw [show 22+4+26=52 by rfl,e] at k
    exact k

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Register
