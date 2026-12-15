type Option[A] = None | Some(A)
type Status = Idle | Failed(String) | Ready(Option[Array[I64,2]])

fun main() => (result:I64) do
    let status:Status=Ready(Some([3,7]))
    return match status with
        Idle => 0
        Failed(reason) => -1
        Ready(option) => match option with
            None => -2
            Some(values) => values[1]
        end
    end
end
