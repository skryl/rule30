import Rule30.PentaTollEastStrikeGridFifoCadenceDropMemory

/-! Both bits that authorize a report come from distinct measured
positions in the actual late recording. This holds even if the entire
initial tape lies on rays whose earlier history was missed. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
open HiddenTile.Ivy.Fifo (Word)
open TrackChime.Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1400

variable {P w : Word} (a : Board P w)

def input (i k : Nat) :=
  let c := settings a
  let f := Reader.trace a.x
  c.point f (3*i+k) (c.date f i (c.hands f i))

def tick (d i k : Nat) := whenAt d (input a i k)
def High (d cut : Nat) (v : Word) (i k : Nat) :=
  let q := tick a d i k
  cut<q ∧ q<cut+v.length ∧ play v (q-cut)=true ∧ Quarter.bit a i k=true

theorem points (i : Nat) (k : Nat) (b : k=1 ∨ k=26) :
    input a i k∈(settings a).receipts (Reader.trace a.x) (i+1) := by
  rw [Settings.receipts,Settings.request]
  apply List.mem_append_right
  apply List.mem_append_right
  rcases b with rfl|rfl <;> simp [input]

theorem wire (i k : Nat) :
    Reader.site (input a i k)=a.device.tap (3*i+k)+↑(input a i k) := by
  dsimp only [input,Settings.point,Settings.stamp]
  rw [Reader.found a]
  exact (planning _ _ _ _).2.1

theorem tap (i k : Nat) :
    Reader.trace a.x (input a i k)=Quarter.bit a i k := by
  rw [←Reader.measured a i k]
  dsimp only [input,Settings.point,Settings.bit,Settings.check,Settings.atRank,Settings.read]

theorem western (b : a.d=8) (d cut i k : Nat) (l : cut.log2+8≤i) :
    eligible d cut (input a i k) := by
  have := a.depth (3*i+k)
  rw [eligible,addr,wire]
  omega

theorem distinct (b : a.d=8) (d cut i : Nat) (l : cut.log2+8≤i) :
    tick a d i 1≠tick a d i 26 := by
  have e (k : Nat) : depth (tick a d i k)=
      (↑(8*d:Nat)-a.device.tap (3*i+k)).toNat := by
    rw [tick,whenAt,request,appointment,addr,wire,
      show (↑(input a i k):Int)-(a.device.tap (3*i+k)+↑(input a i k)-↑(8*d:Nat))
        =↑(8*d:Nat)-a.device.tap (3*i+k) by omega]
  have p := a.depth (3*i+1)
  have q := a.device.decreasing (show 3*i+1<3*i+26 by omega)
  intro h
  have r := congrArg depth h
  rw [e,e] at r
  omega

theorem actualPair {y : Row} {d : Nat} (e : y=Glide.translated a.x (8*d))
    (blank : ∀j : Int,0<j → y j=false) (b : a.d=8) (cut u i : Nat)
    (g : test y (settings a) d cut (segment (trace y) cut u) i=true) :
    Quarter.high a i ∧ tick a d i 1≠tick a d i 26 ∧
      High a d cut (segment (trace y) cut u) i 1 ∧
      High a d cut (segment (trace y) cut u) i 26 := by
  obtain ⟨l,p,z⟩ := correct e blank _ _ _ _ g
  have r := (Reader.accepts a i).mp p
  have f (k : Nat) (s : k=1 ∨ k=26) (h : Quarter.bit a i k=true) :
      High a d cut (segment (trace y) cut u) i k := by
    obtain ⟨_,q,b',o⟩ := z _ (points a i k s) (western a b d cut i k l)
    exact ⟨q,b',o.trans ((tap a i k).trans h),h⟩
  exact ⟨r,distinct a b d cut i l,f 1 (.inl rfl) r.2.1,f 26 (.inr rfl) r.2.2⟩

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Reader.Drop
