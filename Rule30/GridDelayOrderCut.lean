import Rule30.GridDelayOrderPath

/-!
The initial physical row has an input-independent cut at every
width. Everything to its east depends only on the writer x.
Everything to its west depends only on the query u.
-/
namespace Rule30.Grid.DelayWord.Order
open ForwardLoom ForwardLoom.Weave

def writer (x : Word) := program (write true 1 x)
def depth (n : Nat) := 3885*limit n+2484*n
def skew0 (n : Nat) := 91*limit n+64*n

def rest (n : Nat) (u : Word) := program
  (Bank.pairs (units n-n)++tests false (units n-limit n)++
    tests true (11*units n-limit n)++ask 1 u)

theorem parts (x u : Word) :
    program (code x u)=writer x++rest x.length u ∧
    width (writer x)=depth x.length ∧ offset (writer x)=skew0 x.length := by
  obtain ⟨a,b⟩ := geometry true 1 x
  have h := Drift.length_eq (write true 1 x)
  rw [a,b,Nat.one_mul] at h
  refine ⟨?_,?_⟩
  · simp only [code,writer,rest,program,List.flatMap_append,List.append_assoc]
  unfold writer depth skew0
  omega

private theorem skip {as : List Block} (bs : List Block) (p i : Nat) (h : width as≤i) :
    lower (as++bs) p i=lower bs (p+offset as) (i-width as) := by
  induction as generalizing i p with
  | nil => simp [width,offset]
  | cons a as ih =>
    rw [width] at h
    rw [List.cons_append,lower,if_neg (by omega),ih _ _ (by omega),offset,width,
      ←Nat.add_assoc,Nat.sub_sub]

private theorem keep {as : List Block} (bs : List Block) (p i : Nat) (h : i<width as) :
    lower (as++bs) p i=lower as p i := by
  induction as generalizing i p with
  | nil => simp [width] at h
  | cons a as ih =>
    rw [width] at h
    rw [List.cons_append,lower,lower]
    split
    · rfl
    exact ih _ _ (by omega)

def cut (n : Nat) : Int := ↑(size n)-↑(depth n)-move n

theorem split (x y u v : Word) (h : x.length=y.length) (i : Int) :
    row x u i=if i<cut x.length then row y u i else row x v i := by
  obtain ⟨a,b,c⟩ := parts x u
  obtain ⟨f,g,k⟩ := parts y u
  have d := large x.length
  have e : depth x.length≤size x.length := by unfold size units depth;omega
  rw [h.symm] at g k f
  unfold row atCut native cut
  rw [←h]
  by_cases l : move x.length+i<0
  · rw [if_pos l,if_pos (by omega),if_pos l]
  simp only [if_neg l,place]
  by_cases p : move x.length+i<(size x.length:Int)
  · simp only [if_pos p]
    rw [a,f,(parts x v).1]
    split
    · rw [skip _ _ _ (by rw [b];omega),skip (as:=writer y) _ _ _ (by rw [g];omega),
        b,g,c,k]
    rw [keep _ _ _ (by rw [b];omega),keep _ _ _ (by rw [b];omega)]
  simp only [if_neg p,if_neg (by omega : ¬i<↑(size x.length)-↑(depth x.length)-move x.length)]

end Rule30.Grid.DelayWord.Order
