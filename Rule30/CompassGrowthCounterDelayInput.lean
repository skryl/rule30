import Rule30.CompassGrowthCounterDelayStored

/-!
One binary encoder accepts the program, original state, chosen
instruction number and a timing bit. Both timing choices yield
finite patches of exactly the same length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Delay
open Pulse (Word)
open Scale.Fresh (Ready)

variable {k : Nat} (p : Program k) (c : State k) (n : Nat) (b : Bool)

def input : Word := b::Pulse.pack (Four.Signed.digits n) (Stored.input p c)

def mount (w : Word) : Window :=
  let b := w.headD false
  let (d,a) := Pulse.parse w.tail
  let n := Watched.pack d
  consult (Watched.pack (Pulse.parse a).1) fun k p =>
    row p (load k (Table.parse (limit k) a)) n b

theorem mounted : mount (input p c n b)=row p c n b := by
  have y : Watched.pack (Pulse.parse (Stored.input p c)).1=(tag p c.pc).val := by
    rw [Stored.input,Table.input,Pulse.parsed,Tally.digits_eq]
    rfl
  simp only [mount,input,List.headD_cons,List.tail_cons,Pulse.parsed,Tally.digits_eq,y]
  rw [used,Stored.input,Table.parsed,restored]

def encode (f : Word → Window) : Encoding where
  left := Watched.code.right
  right := Watched.code.right
  start w := -↑(f w).bound
  data w := patch (f w)

theorem assembled (f : Word → Window) (w : Word) (g : Ready (f w).data (-↑(f w).bound)) :
    (encode f).row w=(f w).data := by
  funext i
  rw [Encoding.row]
  simp only [encode]
  split
  · rw [g.edge.2 _ (by assumption)]
    simp [Watched.code,Period.read]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -↑(f w).bound+↑(i- -↑(f w).bound).toNat=i by omega]
  rename_i h
  simp only [patch,List.length_ofFn] at h
  rw [g.high _ (by omega)]
  simp [Watched.code,Period.read]

def code := encode mount

theorem prepare (e : k%2=0) : code.row (input p c n b)=(row p c n b).data := by
  have g : Ready (mount (input p c n b)).data (-↑(mount (input p c n b)).bound) := by
    rw [mounted]
    exact support p c n e b
  rw [code,assembled mount _ g,mounted]

theorem difference (e : k%2=0) :
    let u := input p c n false
    let v := input p c n true
    (code.data u).length=(code.data v).length ∧ code.start u=code.start v ∧
      ∀ i, code.row v i≠code.row u i ↔ i=address p c n := by
  obtain ⟨f,_,_,d,g⟩ := pair p c n
  dsimp only
  rw [prepare p c n false e,prepare p c n true e]
  refine ⟨?_,?_,?_⟩
  · simp only [code,encode,mounted,patch,List.length_ofFn,f]
  · simp only [code,encode,mounted,f]
  intro i
  by_cases l : i=address p c n
  · rw [l,d]
    simp
  rw [g i l]
  simp [l]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Delay
