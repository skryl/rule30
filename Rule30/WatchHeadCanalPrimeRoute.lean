import Rule30.WatchHeadCanalPrimeField

/-! Every hop in a packet route includes the same passing
delivery before the request. Vetoing this delivery at even one
intermediate station silences that station and all farther west. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime

def test (start j : Nat) := start+129*j+109
def receiver (b : Int) (j : Nat) := b-41*↑j-41
variable {x : Row} {b : Int} {t : Nat}

theorem route (p : Pulse (run x t) b) (j : Nat) :
    let a := receiver b j
    let u := test t j
    packet a (run x (u-13))=idle ∧
    contact (run x u) a ∧ packet a (run x u)=prime ∧
    packet a (run x (u+13))=request := by
  have b' := (p.arrival j).2
  rw [←run_add] at b'
  obtain ⟨e,h,g,f,_⟩ := traffic b'
  dsimp only [receiver,test]
  rw [show t+129*j+109-13=t+129*j+96 by omega,
    show t+129*j+109+13=t+129*j+122 by omega,
    run_add _ (t+129*j) 96,run_add _ (t+129*j) 109,run_add _ (t+129*j) 122]
  exact ⟨e,h,g,f⟩

theorem restore (p : Pulse (run x t) b) (j : Nat) :
    let a := receiver b j
    let y := run x (test t j)
    Off (edit a idle y) a ∧
    Off (edit a (true,true,true,true,true) y) a ∧
    Off (edit a (true,true,false,false,true) y) a := by
  have h := (route p j).2.1
  exact ⟨response idle h,response (true,true,true,true,true) h,
    response (true,true,false,false,true) h⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Prime
