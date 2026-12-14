import Rule30.Quad.GliderPass

/-! The marker controls a write on a literal data ray. One tick later
the new value is copied locally. A separate report ray carries the bit
on the enabled run and zero otherwise. -/
namespace Rule30.Quad.Glider
open Packet Ruler

structure Result (x : Row) (j : Int) (q b : Bool) : Prop where
  literal : x (j+267)=b
  stored : x (j+40)=b
  toggled : frame x 23 (j+40)=(!b)
  input : frame x 181 (j+267)=(!b)
  gap : frame x 181 (j+268)=false
  enable : frame x 181 (j+269)=(!q)
  low : frame x 182 (j+265)=false
  middle : frame x 182 (j+266)=false
  rewritten : frame x 182 (j+267)=(b ^^ q)
  copied : frame x 183 (j+265)=(b ^^ q)
  report : frame x 186 (j+266)=(q && b)

private theorem checks (q b : Bool) :
    let a := sample q b
    (evolve (tile b 0) 23).testBit 40=(!b) ∧
    a.testBit 267=(!b) ∧ a.testBit 268=false ∧ a.testBit 269=(!q) ∧
    (evolve a 1).testBit 265=false ∧ (evolve a 1).testBit 266=false ∧
    (evolve a 5).testBit 266=(q && b) := by
  decide +revert +kernel

variable {x : Row} {j : Int} {q b : Bool}

theorem copy (h : x (j+265)=false) (r : x (j+266)=false) :
    frame x 1 (j+265)=x (j+267) := by
  rw [frame,show 1=0+1 by decide,run,step,run,
    show j+265+↑(0+1:Nat)-1=j+265 by omega,
    show j+265+↑(0+1:Nat)+1=j+267 by omega,
    show j+265+↑(0+1:Nat)=j+266 by omega,h,r]
  simp [localRule]

private theorem update (x : Row) (j : Int) (t : Nat) :
    frame x (t+1) (j+267)=localRule (frame x t (j+267))
      (frame x t (j+268)) (frame x t (j+269)) := by
  simp only [frame,run,step]
  congr 1 <;> congr 1 <;> omega

theorem result (h : Has x j 523 (tile b 0)) (s : Has (frame x 181) j 278 (sample q b)) :
    Result x j q b := by
  obtain ⟨z,a,c,d,e,f,g⟩ := checks q b
  have r := after s 1 (m:=276) (by decide)
  have w := after s 5 (m:=268) (by decide)
  rw [←add] at r w
  have i : frame x 181 (j+267)=(!b) := (s 267 (by decide)).symm.trans a
  have mask : frame x 181 (j+268)=false := (s 268 (by decide)).symm.trans c
  have en : frame x 181 (j+269)=(!q) := (s 269 (by decide)).symm.trans d
  have lo : frame x 182 (j+265)=false := (r 265 (by decide)).symm.trans e
  have mid : frame x 182 (j+266)=false := (r 266 (by decide)).symm.trans f
  have put : frame x 182 (j+267)=(b ^^ q) := by
    rw [show 182=181+1 by decide,update,i,mask,en]
    cases b <;> cases q <;> rfl
  have out := (copy lo mid).trans put
  rw [←add] at out
  exact ⟨(h 267 (by decide)).symm.trans (marks b).2.1,
    (h 40 (by decide)).symm.trans (marks b).2.2.1,
    (after h 23 (m:=477) (by decide) 40 (by decide)).symm.trans z,
    i,mask,en,lo,mid,put,out,(w 266 (by decide)).symm.trans g⟩

theorem event (h : Has x j 523 (tile b 0)) (r : Entry x (j+523) q) :
    Quiet x j 24 390 ∧ Result x j q b ∧ Entry (frame x 390) j q := by
  obtain ⟨a,c,d⟩ := cross h r
  exact ⟨a,result h c,d⟩

end Rule30.Quad.Glider
