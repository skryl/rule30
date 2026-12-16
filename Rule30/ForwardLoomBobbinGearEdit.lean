import Rule30.ForwardLoomBobbinGearFeed
import Rule30.ForwardLoomBobbinSpoolErase

/-! A one-bit edit of a generated AND answer changes the returning
operand permanently. The surrounding cells survive, with a shorter
period after the transition. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear
open HiddenTile.Ivy.Fifo (Word line)

def file (l r : File) (b : Bool) : File := l++⟨true,b,false⟩::r
def spent := lead 1 true ++ O ++ tail 1 true
def edited (l r : File) := body 1 false l ++ spent ++ page 1 r

theorem charge (l r : File) :
    work (file l r true)=work (file l r false)+5 ∧
    period (file l r true)=period (file l r false)+20 := by
  have a : work (file l r true)=work (file l r false)+5 := by
    induction l with
    | nil =>
      change 15360+work r=15355+work r+5
      omega
    | cons c l ih =>
      change size false c+work (file l r true)=size false c+work (file l r false)+5
      omega
  rw [a,period,period,a]
  omega

theorem changed (l r : File) :
    ∃u v : Word,u.length=work l+site 1 ∧
      page 1 (file l r true)=u++true::v ∧ edited l r=u++false::v := by
  refine ⟨body 1 false l++lead 1 true++[false],
    [false,false,false]++tail 1 true++page 1 r,?_,?_,?_⟩
  · rw [List.length_append]
    exact childSize l true
  · rw [page,file,layout,frame]
    simp only [List.append_assoc,page,
      show slot (port 1 true) false true=X by rfl,show slot 1 false false=[] by rfl,
      List.nil_append]
    rfl
  rw [edited,spent]
  simp only [List.append_assoc]
  rfl

theorem editedStep (l r : File) :
    Part (phi 1) (edited l r) (phi 2) (page 2 (file l r false)) := by
  have v : Part (phi (port 1 true)) O (phi (port 1 true)) [] := by constructor <;> rfl
  have q := ((leadStep 1 true).join v).join (tailStep 1 true)
  rw [List.append_nil] at q
  have f : Part (phi 1) spent (phi 1) (frame 2 false ⟨true,false,false⟩) := by
    simp only [frame,show slot (port 2 true) false false=[] by rfl,
      show slot 2 false false=[] by rfl,List.append_nil]
    exact q
  rw [page,file,layout]
  exact ((bodyStep 1 false l).join f).join ((bodyStep 1 false r).join (endStep 1))

theorem editSize (l r : File) : (edited l r).length=work (file l r false)+5+7698 := by
  obtain ⟨u,v,_,a,b⟩ := changed l r
  have h : (edited l r).length=(page 1 (file l r true)).length := by
    rw [b,a,List.length_append,List.length_append,List.length_cons,List.length_cons]
  rw [h,pageSize,(charge l r).1]
  rfl

theorem recoverEdit {x : Word} {s : Nat} {l r : File}
    (e : phase s=phi 1) (h : line source x s=edited l r) :
    atPage x (file l r false) 1 (s+5+period (file l r false)) := by
  let w := file l r false
  have g := (editedStep l r).whole e h
  rw [editSize] at g
  have a : atPage x w 2 (s+(work w+5+7698)) := g
  have b : atPage x w 1 (s+(work w+5+7698)+work w+7673+work w+7600+work w+7659) :=
    turn (turn (turn a))
  rwa [show s+(work w+5+7698)+work w+7673+work w+7600+work w+7659=s+5+period w by
    unfold period; omega] at b

theorem prefixEdit {x : Word} {s : Nat} {l r : File}
    (h : atPage x (file l r true) 1 s) :
    let y := zeros s++edited l r
    ∃v,line source x (s+(work l+site 1))=true::v ∧
      line source y (s+(work l+site 1))=false::v := by
  have p := (Spool.restart (edited l r) s 0).1
  obtain ⟨u,v,a,b,c⟩ := changed l r
  have f := sweep (h.2.trans b)
  have g := sweep (p.trans c)
  rw [a] at f g
  exact ⟨_,f,g⟩

theorem unique {x y : Word} {s : Nat}
    (h : line source x s=line source y s) (k : Nat) :
    line source x (s+k)=line source y (s+k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.add_succ,HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick,ih]

theorem fault {x : Word} {s : Nat} {l r : File}
    (h : atPage x (file l r true) 1 s) :
    let d := s+(work l+site 1)
    ∃v,line source x d=true::v ∧
      ∀y,line source y d=false::v → ∀k,
        atPage y (file l r false) 1
          (s+5+period (file l r false)+period (file l r false)*k) := by
  obtain ⟨v,a,b⟩ := prefixEdit h
  refine ⟨v,a,?_⟩
  intro y f k
  have q := cycle (recoverEdit h.1 (Spool.restart (edited l r) s 0).1) k
  refine ⟨q.1,?_⟩
  let t := s+5+period (file l r false)+period (file l r false)*k
  have low : s+(work l+site 1) ≤ t := by
    have p : work l ≤ work (file l r false) := by
      clear q h b f a t
      induction l with
      | nil => exact Nat.zero_le _
      | cons c l ih => exact Nat.add_le_add_left ih (size false c)
    have e : site 1=5162 := rfl
    unfold t period
    omega
  have u := unique (f.trans b.symm) (t-(s+(work l+site 1)))
  rw [Nat.add_sub_of_le low] at u
  exact u.trans q.2

theorem loss (l r : File) (k : Nat) :
    let w := file l r true
    let x := seed w
    let s := start w+period w*k
    let a := file l r false
    let y := zeros s++edited l r
    (∃v,line source x (s+(work l+site 1))=true::v ∧
        line source y (s+(work l+site 1))=false::v) ∧
    ∀m,let u := s+period w*(m+1)
       let t := s+5+period a+period a*m
       field x (u+(work l+site 1))=some true ∧
       field y (t+(work l+site 1))=some false ∧
       field x (u+3*work w+22971+(work l+5147))=some true ∧
       field y (t+3*work a+22971+(work l+5147))=some false := by
  have h := runs (file l r true) k
  refine ⟨prefixEdit h,?_⟩
  intro m
  have p := cycle h (m+1)
  have q := cycle (recoverEdit h.1 (Spool.restart (edited l r) _ 0).1) m
  exact ⟨output p 1,output q 1,recovered (home p),recovered (home q)⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Gear
