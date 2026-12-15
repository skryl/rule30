import Rule30.ForwardLoomSeamSix

/-! The final frame and a hypothetical ordinary true frame give
the same eastern row at their end. Their next clocks agree at offset
four and separate at offset six. -/
namespace Rule30.ForwardLoom.Seam
open Watched Watched.Control

def complete (u : Word) := u++[true]

theorem paired (u : Word) : 20*(complete u).length=total u := by
  simp [complete,total]

variable {u : Word} {n : Nat} (h : Prefix u true n)
include h

theorem Prefix.extended : Prefix (complete u) true (n+1) :=
  Prefix.snoc (b:=true) h rfl

theorem Prefix.shares :
    ∃y, Holds y false ∧
      run (seed u) (total u)=launch [] y ∧
      run (seed (complete u)) (total u)=machine [] y := by
  obtain ⟨r,g,f⟩ := h.station
  obtain ⟨z,a,t⟩ := toggle g
  obtain ⟨y,d,k⟩ := exchange a
  have e : run (seed u) (20*u.length)=machine [] r := by simpa using (f []).eq
  have i : run (seed (complete u)) (20*u.length)=machine [true] r := (f [true]).eq
  refine ⟨_,d,?_⟩
  rw [total,Nat.mul_succ,run_add,run_add _ (20*u.length),e,i,machine,machine,
    shape,shape,restBits,restBits,show (20:Nat)=4+16 by decide,
    run_add,run_add _ 4,(t _).eq,(t _).eq,(k (script [])).eq]
  exact ⟨(k []).eq,rfl⟩

omit h

theorem after_four {r : Nat} (g : Holds r false) :
    East (run (launch [] r) 4) (run (machine [] r) 4) 0 ∧
      run (launch [] r) 4 0=run (machine [] r) 4 0 := by
  obtain ⟨_,_,t⟩ := toggle g
  have e : launch [] r=cell (op 3++(true::true::op 3)) r := by
    rw [launch,Watched.Control.expose];rfl
  rw [e,machine,shape,(t _).eq,(t _).eq]
  exact ⟨sameEast _ _ _,rfl⟩

theorem after_six {r : Nat} (g : Holds r false) :
    East (run (launch [] r) 6) (run (machine [] r) 6) 0 ∧
      run (launch [] r) 6 0≠run (machine [] r) 6 0 := by
  have e : launch [] r=cell (op 5++op 3) r := by
    rw [launch,Watched.Control.expose];rfl
  obtain ⟨s,k,a⟩ := tailAt r [] rfl
  rw [e,k,cutSix r g.bits.1,cutSix r g.bits.1,lowBit,lowBit,a]
  exact ⟨sameEast _ _ _,Bool.false_ne_true⟩

theorem extend_ray {x y : Row} {s t : Nat} (l : t≤s)
    (h : East (run x t) (run y t) 0) :
    run x s (↑s-↑t)=run y s (↑s-↑t) ↔ run x t 0=run y t 0 := by
  have a := (h.flight (s-t)).2
  rw [←run_add,←run_add,Nat.add_sub_of_le l,show (0:Int)+↑(s-t:Nat)=↑s-↑t by omega] at a
  exact a

include h

theorem Prefix.endCheck {s : Nat} (l : total u+6≤s) :
    outside (run (seed u) s) s (complete u)=true := by
  obtain ⟨r,g,a,b⟩ := h.shares
  have d := after_four g
  have e := after_six g
  rw [←a,←b,←run_add,←run_add] at d e
  have i := (extend_ray (s:=s) (by omega) d.1).mpr d.2
  have j := mt (extend_ray l e.1).mp e.2
  have t : readTime (complete u)=total u+4 := by rw [readTime,paired]
  have k : probe (run (seed u) s) s (complete u)=true := by
    have z := h.extended.readBit [] (s:=s) (by omega)
    rw [seen,List.append_nil] at z
    unfold probe site at z ⊢
    rw [t] at z ⊢
    rw [i,z];rfl
  rw [outside,k,Bool.true_and,seen,List.append_nil,testSite,paired,show (↑(total u):Int)+6=↑(total u+6:Nat) by omega]
  exact (show ∀p q : Bool,p≠q → (p ^^ q)=true by decide) _ _ j

end Rule30.ForwardLoom.Seam
