import Rule30.WatchVaultData

/-!
A uniform adapter from one raw bit, with no assumptions on any other
bit, into a Duet register. The twenty-five inserted bits are constant.
-/
namespace Rule30.Watched.Control.Motion.Vault.Ray

def loader (n : Nat) : Program := .push 25 13297139 :: turns n

theorem loader_size : width (loader 6)=97 ∧ time (loader 6)=180 := by
  rw [loader,width,time,Op.width,Op.time,(turns_size _).1,(turns_size _).2]
  decide

set_option maxHeartbeats 100000000
set_option maxRecDepth 24000

private theorem off : Effect ⟨1,0⟩ ⟨42,Duet.word 2⟩ (loader 5) := by
  exact checked (limit:=6) (by decide +kernel)

private theorem on : Effect ⟨1,1⟩ ⟨42,Duet.word 1⟩ (loader 6) := by
  exact checked (limit:=4) (by decide +kernel)

def position (b : Bool) : Duet.State := if b then 1 else 3

theorem loaded (x : Nat) :
    legal (loader 6) x=true ∧
    Duet.Holds (result (loader 6) x) (position (x.testBit 0)) := by
  have p : x%2^1=(x.testBit 0).toNat := by
    rw [Nat.testBit_zero]
    by_cases a : x%2=1
    · simp [a]
    simp [a,show x%2=0 by omega]
  cases e : x.testBit 0 with
  | true =>
    rw [e] at p
    exact on p
  | false =>
    rw [e] at p
    obtain ⟨a,b⟩ := off p
    obtain ⟨u,v⟩ := rolling (i:=2) b 1
    obtain ⟨_,_,_,d,f⟩ := join (loader 5) (turns 1) (fun _ => false) x
    have g : loader 6=loader 5++turns 1 := by
      rw [loader,loader,show 6=5+1 by decide,turns_add,List.cons_append]
    rw [g,d,f,a,u]
    exact ⟨rfl,v⟩

end Rule30.Watched.Control.Motion.Vault.Ray
