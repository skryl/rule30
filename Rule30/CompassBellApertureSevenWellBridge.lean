import Rule30.CompassBellApertureSevenWellDrive

namespace Rule30.Watched.Control.Seven.Edge.Well
open FeedRail
open Twist (half)

variable {x y z : Nat} {b e : Bool}

theorem changed (z : Nat) (e : Bool) :
    Spring.replace e (row z) (Ripple.site 0)=row (edit 27 e z) := by
  cases e
  · rfl
  rw [Spring.replace,if_pos rfl,edit,if_pos (by decide)]
  funext j
  rw [flip,row,row]
  by_cases h : 1≤j
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,j=1+↑k := ⟨(j-1).toNat,by omega⟩
    rw [right,right,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases p : k=73
    · subst k;rw [if_pos (by decide)];simp
    rw [if_neg (by unfold Ripple.site;omega)]
    simp [p,Ne.symm p]
  rw [if_neg (by unfold Ripple.site;omega),left _ _ (by omega),left _ _ (by omega)]

theorem tapPath (h : Onward x) (b e : Bool) :
    ∃ z,z.testBit 73=b ∧ Gap (row (pack Ripple.keep (half b x))) 28 (row z) ∧
      ∃ y,Onward y ∧ Gap (row (edit 27 e z)) 252 (row (half (b ^^ e) y)) := by
  obtain ⟨z,q,f,y,w,k⟩ := Ripple.contact h b
  have u : Gap (row (pack Ripple.keep (half b x))) 28 (row (extend z)) := wallStep f
  have p : (extend z).testBit 73=b := by
    rw [show 73=15+Ripple.index by rfl,←Nat.testBit_shiftRight,extend,Motion.trim,q]
  refine ⟨_,p,u,?_⟩
  cases e
  · obtain ⟨a,l,v⟩ := Twist.advance Ripple.keep b h
    rw [show Twist.next Ripple.keep b=b by cases b <;> rfl] at v
    refine ⟨a,l,?_⟩
    rw [Bool.xor_false,show edit 27 false (extend z)=extend z by rfl,←u.eq]
    refine ⟨by rw [←run_add];exact v.eq,?_⟩
    intro i a
    rw [←run_add]
    exact v.silent _ (by omega)
  refine ⟨y,w,?_⟩
  rw [Bool.xor_true,←changed,Spring.replace,if_pos rfl,
    show extend z=train (0+1) z by rfl,Ripple.shifted]
  exact k

theorem tapRun (r : Rail) (f : Gap (row (pack Ripple.keep (half b x))) 28 (row z))
    (k : Gap (row (edit 27 e z)) 252 (row (half (b ^^ e) y))) :
    let s := build (Motion.compile (Spring.slot Ripple.keep) r) (half b x)
    run s 28 (-1)=z.testBit 73 ∧ Spring.spend s e=build r (half (b ^^ e) y) := by
  let s := build (Motion.compile (Spring.slot Ripple.keep) r) (half b x)
  have m := Ripple.clocked (x:=row (pack Ripple.keep (half b x))) r
    (fun _ l => left _ _ l) f (by decide) 252
  have v : shift 75 (run s 28)=paste (delayRail r 0 252) (row z) := by
    unfold s
    rw [←moved,Spring.placed]
    exact m.eq
  constructor
  · change shift 75 (run s 28) (Ripple.site 0)=z.testBit 73
    rw [v,paste,if_neg (by decide)]
    exact right _ _ 73
  have a := prelude r (d:=0) (s:=row (edit 27 e z)) (fun _ l => left _ _ l) k.silent
  rw [k.eq,Spring.plugged r] at a
  have d : shift 75 (Spring.replace e (run s 28) (-1))=
      paste (delayRail r 0 252) (row (edit 27 e z)) := by
    rw [show (-1:Int)=Ripple.site 0-↑(75:Nat) by decide,Spring.translate,v,←changed]
    cases e
    · rfl
    exact Ripple.changePlug _ _ _
  change Spring.spend s e=_
  rw [Spring.spend,←moved,d]
  exact a.eq

theorem playRun (g : Twist.Command) (r : Rail)
    (f : Gap (row (pack g (half b x))) 280 (row y)) :
    shift 75 (run (build (Motion.compile (Spring.slot g) r) (half b x)) 280)=build r y := by
  rw [←moved,Spring.placed,←Spring.plugged,←f.eq]
  exact (prelude r (d:=0) (s:=row (pack g (half b x))) (fun _ l => left _ _ l) f.silent).eq

end Rule30.Watched.Control.Seven.Edge.Well
