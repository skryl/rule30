import Rule30.DoubleTapePentRadixSerial

/-!
Reading two serial bits computes their sum as the physical packet
number. All four cases preserve the rest of the command stream.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Serial
open Two.Feedback Control Routing.Op Rule30.Packet Rule30.Plan.Packed
set_option Elab.async false

variable {x y : Row}

def sum (a b : Bool) : State := ⟨a.toNat+b.toNat,by cases a <;> cases b <;> decide⟩

private theorem guard (a b : Bool) :
    (Packet.evolve (bits a b) 1).testBit 13=
      (Packet.evolve (bits false true) 1).testBit 13 := by decide +revert +kernel

theorem Contact.below (h : Contact x y) (a b : Bool) : lane (run (entered x a b) 8) y := by
  have two (j : Int) (l : j≤ -254) : run (entered x a b) 1 j=run x 2 j := by
    by_cases e : j= -254
    · subst j
      have u := (h.last a b).after (m:=19) 1 (by decide)
      have v := (h.last false true).after (m:=19) 1 (by decide)
      rw [h.natural,←run_add] at v
      exact (u 13 (by decide)).symm.trans ((guard a b).trans (v 13 (by decide)))
    rw [show 2=1+1 by decide,run_add]
    apply light_cone
    intro k _ lk
    rw [entered,put,if_neg (by omega),second]
    exact light_cone (fun j _ hi => if_neg (by omega))
  intro j hj
  rw [←h.lower _ hj,shift,shift,show 8=1+7 by decide,show 9=2+7 by decide,run_add,run_add]
  exact light_cone (fun i _ hi => two i (by omega))

private def width (a b : Bool) := [11,10,8,9][idx (a,b)]!
private def code (a b : Bool) := [1714,78,78,430][idx (a,b)]!
private def plan (a b : Bool) := Stride.parse (if a && !b then "1133" else "1313")
private def final (a b : Bool) : Dense.Steps :=
  [(10,["13333","33313","33313","33133"][idx (a,b)]!)]

private theorem checked (a b : Bool) :
    Stride.checkSteps (code a b) (width a b) 21 (bits a b) (plan a b)=true ∧
    Stride.elapsed (plan a b)=8 ∧
    Five.check (sum a b) [140453] (final a b) (width a b) (code a b)=true := by
  decide +revert +kernel

theorem Contact.add (h : Contact x y) (a b : Bool) :
    Five.Held (shift (run (entered x a b) 21) (-266)) y (sum a b) := by
  obtain ⟨u,v,w⟩ := checked a b
  have c := Stride.sound (h.last a b) u
  rw [v] at c
  have f : Has (shift (run (entered x a b) 8) (-260)) 0 (width a b) (code a b) := by
    intro i hi
    rw [c _ hi,shift]
    congr 1;omega
  have e := Five.run_all (s:=sum a b) (qs:=[140453]) (ps:=final a b)
    (by decide +kernel) (h.below a b) f w
  have d (z : Row) : Recurrent.frame (shift z (-260)) 1=shift (run z 13) (-266) := by
    funext j
    change run (fun i => z (i-260)) 13 (j-6)=run z 13 _
    rw [Recurrent.translate]
    congr 1;omega
  rw [show [140453].length=1 by rfl,d,←run_add] at e
  exact e

/-- The four physical choices give three distinct packets. -/
theorem Contact.serial (h : Contact x y) (a b : Bool) :
    put a x (-252)=a ∧ second x a (-252)=true ∧ entered x a b (-252)=b ∧
      Five.Held (shift (run (entered x a b) 21) (-266)) y (sum a b) :=
  ⟨rfl,h.next a,rfl,h.add a b⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Fifo.Serial
